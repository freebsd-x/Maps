# Maps

Maps for FreeBSD-X, drawn from [OpenStreetMap](https://www.openstreetmap.org/copyright).

- **Search** for a place and choose from what was found, or type `37.5665, 126.978`.
- **Save** a place under a name of your own; click the map to pick any spot.
- **Measure** along the points you click, in straight lines.

It opens where it was left. What you search for goes to OpenStreetMap's search
(nominatim.openstreetmap.org) and nowhere else; the places you keep stay on this
computer.

Part of **FreeBSD-X**, a GUI platform for FreeBSD. The full workspace is a
multi-repo project assembled with the [`repo`](https://gerrit.googlesource.com/git-repo)
tool:

```sh
repo init -u https://github.com/freebsd-x/manifest.git
repo sync
```

## License

Released under the MIT License — see [LICENSE](LICENSE).
