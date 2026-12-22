# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Both standard via enclosures must be clean at a wire end and inside a wire."""
def cases():
    for lower in range(1, 7):
        name = f'VIA{lower}{lower+1}'
        for inside in (False, True):
            items = [('V', name, 0, 0)]
            for layer in (lower, lower+1):
                low, high = (-150,150) if inside else (0,150)
                points = (0,low,0,high) if layer%2 else (low,0,high,0)
                items.append(('W', f'M{layer}', *points, 0, 0))
            location = 'interior' if inside else 'endpoint'
            yield f'{name} at {location}', [('a',items)], '*', False
