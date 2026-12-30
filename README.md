# Trade Signals Pro

A browser-based crypto and gold market dashboard with live market data, technical analysis, multi-timeframe trend information, alerts, and paper-trade tracking.

## Run locally

1. Download or clone this repository.
2. Open `index.html` in a modern browser.
3. Allow network access so the dashboard can request market data from its configured public data providers.

No Node.js, Python, build step, or package installation is required for the standalone HTML version.

## Deploy with GitHub Pages

1. Upload `index.html`, `README.md`, and `LICENSE` to the root of your GitHub repository.
2. Open **Settings → Pages**.
3. Under **Build and deployment**, choose **Deploy from a branch**.
4. Select the `main` branch and `/(root)`, then save.
5. Open the published URL shown in the Pages section.

## API keys and security

The current standalone dashboard uses its configured public market-data endpoints. Do not paste private exchange API keys, API secrets, passwords, or account credentials into `index.html` or any file committed to GitHub. A browser-only app cannot keep secrets confidential. If authenticated exchange access is added later, route it through a secure backend and store credentials in server-side environment variables.

## Disclaimer

This project is for educational and informational purposes only. Market data may be delayed, incomplete, or unavailable. Signals are not guaranteed and are not financial advice. Trading cryptocurrencies and other assets involves risk, including loss of capital. Verify information independently before making decisions.

