/* Trade Signals Pro service worker.
 * Shows notifications delivered by the page or by a configured Web Push backend.
 * A push backend/subscription endpoint is required for alerts after the page closes.
 */
self.addEventListener('install', event => { self.skipWaiting(); });
self.addEventListener('activate', event => { event.waitUntil(self.clients.claim()); });

self.addEventListener('push', event => {
  let payload = {};
  try { payload = event.data ? event.data.json() : {}; }
  catch (_) { payload = { body: event.data ? event.data.text() : 'A new market alert is available.' }; }
  const title = payload.title || 'Trade Signals Pro alert';
  const options = {
    body: payload.body || 'A new verified market signal is available.',
    icon: payload.icon || './icon.svg',
    badge: payload.badge || './icon.svg',
    tag: payload.tag || 'trade-signals-push',
    renotify: true,
    requireInteraction: true,
    vibrate: [350, 150, 350, 150, 500],
    data: { url: payload.url || './' }
  };
  event.waitUntil(self.registration.showNotification(title, options));
});

self.addEventListener('notificationclick', event => {
  event.notification.close();
  const target = new URL((event.notification.data && event.notification.data.url) || './', self.location.href).href;
  event.waitUntil((async () => {
    const windows = await self.clients.matchAll({ type: 'window', includeUncontrolled: true });
    for (const client of windows) {
      if ('focus' in client) { await client.focus(); if ('navigate' in client) await client.navigate(target); return; }
    }
    if (self.clients.openWindow) await self.clients.openWindow(target);
  })());
});
