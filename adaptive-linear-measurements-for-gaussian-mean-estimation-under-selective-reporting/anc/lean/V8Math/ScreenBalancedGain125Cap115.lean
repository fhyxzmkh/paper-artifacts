import V8Math.ScreenGridChord

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 100000000

namespace V8.RealModel.ScreenGrid

private def balancedGain125Cap115_0000 (i : ℕ) : ℕ :=
  if i < 32 then
    if i < 16 then
      if i < 8 then
        if i < 4 then
          if i < 2 then
            if i < 1 then
              0
            else
              9999999999999
          else
            if i < 3 then
              19999999999999
            else
              29999999999999
        else
          if i < 6 then
            if i < 5 then
              39999999999999
            else
              49999999999999
          else
            if i < 7 then
              59999999999999
            else
              69999999999999
      else
        if i < 12 then
          if i < 10 then
            if i < 9 then
              79999999999999
            else
              89999999999999
          else
            if i < 11 then
              99999999999999
            else
              109999999999999
        else
          if i < 14 then
            if i < 13 then
              119999999999999
            else
              129999999999999
          else
            if i < 15 then
              139999999999999
            else
              149999999999999
    else
      if i < 24 then
        if i < 20 then
          if i < 18 then
            if i < 17 then
              159999999999999
            else
              169999999999999
          else
            if i < 19 then
              179999999999999
            else
              189999999999999
        else
          if i < 22 then
            if i < 21 then
              199999999999999
            else
              209999999999999
          else
            if i < 23 then
              219999999999999
            else
              229999999999999
      else
        if i < 28 then
          if i < 26 then
            if i < 25 then
              239999999999999
            else
              249999999999999
          else
            if i < 27 then
              259999999999999
            else
              269999999999999
        else
          if i < 30 then
            if i < 29 then
              279999999999999
            else
              289999999999999
          else
            if i < 31 then
              299999999999999
            else
              309999999999999
  else
    if i < 48 then
      if i < 40 then
        if i < 36 then
          if i < 34 then
            if i < 33 then
              319999999999999
            else
              329999999999999
          else
            if i < 35 then
              339999999999999
            else
              349999999999999
        else
          if i < 38 then
            if i < 37 then
              359999999999999
            else
              369999999999999
          else
            if i < 39 then
              379999999999999
            else
              389999999999999
      else
        if i < 44 then
          if i < 42 then
            if i < 41 then
              399999999999999
            else
              409999999999999
          else
            if i < 43 then
              419999999999999
            else
              429999999999999
        else
          if i < 46 then
            if i < 45 then
              439999999999999
            else
              449999999999999
          else
            if i < 47 then
              459999999999999
            else
              469999999999999
    else
      if i < 56 then
        if i < 52 then
          if i < 50 then
            if i < 49 then
              479999999999999
            else
              489999999999999
          else
            if i < 51 then
              499999999999999
            else
              509999999999999
        else
          if i < 54 then
            if i < 53 then
              519999999999999
            else
              529999999999999
          else
            if i < 55 then
              539999999999999
            else
              549999999999999
      else
        if i < 60 then
          if i < 58 then
            if i < 57 then
              559999999999999
            else
              569999999999999
          else
            if i < 59 then
              579999999999999
            else
              589999999999999
        else
          if i < 62 then
            if i < 61 then
              599999999999999
            else
              609999999999999
          else
            if i < 63 then
              619999999999999
            else
              629999999999999

private theorem balancedGain125Cap115_0000_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0000 (0+j.val) = gainNode 125 115 (0+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0064 (i : ℕ) : ℕ :=
  if i < 96 then
    if i < 80 then
      if i < 72 then
        if i < 68 then
          if i < 66 then
            if i < 65 then
              639999999999999
            else
              649999999999999
          else
            if i < 67 then
              659999999999999
            else
              669999999999999
        else
          if i < 70 then
            if i < 69 then
              679999999999999
            else
              689999999999999
          else
            if i < 71 then
              699999999999999
            else
              709999999999999
      else
        if i < 76 then
          if i < 74 then
            if i < 73 then
              719999999999999
            else
              729999999999999
          else
            if i < 75 then
              739999999999999
            else
              749999999999999
        else
          if i < 78 then
            if i < 77 then
              759999999999999
            else
              769999999999999
          else
            if i < 79 then
              779999999999999
            else
              789999999999999
    else
      if i < 88 then
        if i < 84 then
          if i < 82 then
            if i < 81 then
              799999999999999
            else
              809999999999999
          else
            if i < 83 then
              819999999999999
            else
              829999999999999
        else
          if i < 86 then
            if i < 85 then
              839999999999999
            else
              849999999999999
          else
            if i < 87 then
              859999999999999
            else
              869999999999999
      else
        if i < 92 then
          if i < 90 then
            if i < 89 then
              879999999999999
            else
              889999999999999
          else
            if i < 91 then
              899999999999999
            else
              909999999999999
        else
          if i < 94 then
            if i < 93 then
              919999999999999
            else
              929999999999999
          else
            if i < 95 then
              939999999999999
            else
              949999999999999
  else
    if i < 112 then
      if i < 104 then
        if i < 100 then
          if i < 98 then
            if i < 97 then
              959999999999999
            else
              969999999999999
          else
            if i < 99 then
              979999999999999
            else
              989999999999999
        else
          if i < 102 then
            if i < 101 then
              999999999999999
            else
              1009999999999999
          else
            if i < 103 then
              1019999999999999
            else
              1029999999999999
      else
        if i < 108 then
          if i < 106 then
            if i < 105 then
              1039999999999999
            else
              1049999999999999
          else
            if i < 107 then
              1059999999999999
            else
              1069999999999999
        else
          if i < 110 then
            if i < 109 then
              1079999999999999
            else
              1089999999999999
          else
            if i < 111 then
              1099999999999999
            else
              1109999999999999
    else
      if i < 120 then
        if i < 116 then
          if i < 114 then
            if i < 113 then
              1119999999999999
            else
              1129999999999999
          else
            if i < 115 then
              1139999999999999
            else
              1149999999999999
        else
          if i < 118 then
            if i < 117 then
              1159999999999999
            else
              1169999999999999
          else
            if i < 119 then
              1179999999999999
            else
              1189999999999999
      else
        if i < 124 then
          if i < 122 then
            if i < 121 then
              1199999999999999
            else
              1209999999999999
          else
            if i < 123 then
              1219999999999999
            else
              1229999999999999
        else
          if i < 126 then
            if i < 125 then
              1239999999999999
            else
              1249999999999999
          else
            if i < 127 then
              1259999999999999
            else
              1269999999999999

private theorem balancedGain125Cap115_0064_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0064 (64+j.val) = gainNode 125 115 (64+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0128 (i : ℕ) : ℕ :=
  if i < 160 then
    if i < 144 then
      if i < 136 then
        if i < 132 then
          if i < 130 then
            if i < 129 then
              1279999999999999
            else
              1289999999999999
          else
            if i < 131 then
              1299999999999999
            else
              1309999999999999
        else
          if i < 134 then
            if i < 133 then
              1319999999999999
            else
              1329999999999999
          else
            if i < 135 then
              1339999999999999
            else
              1349999999999999
      else
        if i < 140 then
          if i < 138 then
            if i < 137 then
              1359999999999999
            else
              1369999999999999
          else
            if i < 139 then
              1379999999999999
            else
              1389999999999999
        else
          if i < 142 then
            if i < 141 then
              1399999999999999
            else
              1409999999999999
          else
            if i < 143 then
              1419999999999999
            else
              1429999999999999
    else
      if i < 152 then
        if i < 148 then
          if i < 146 then
            if i < 145 then
              1439999999999999
            else
              1449999999999999
          else
            if i < 147 then
              1459999999999999
            else
              1469999999999999
        else
          if i < 150 then
            if i < 149 then
              1479999999999999
            else
              1489999999999999
          else
            if i < 151 then
              1499999999999999
            else
              1509999999999999
      else
        if i < 156 then
          if i < 154 then
            if i < 153 then
              1519999999999999
            else
              1529999999999999
          else
            if i < 155 then
              1539999999999999
            else
              1549999999999999
        else
          if i < 158 then
            if i < 157 then
              1559999999999999
            else
              1569999999999999
          else
            if i < 159 then
              1579999999999999
            else
              1589999999999999
  else
    if i < 176 then
      if i < 168 then
        if i < 164 then
          if i < 162 then
            if i < 161 then
              1599999999999999
            else
              1609999999999999
          else
            if i < 163 then
              1619999999999999
            else
              1629999999999999
        else
          if i < 166 then
            if i < 165 then
              1639999999999999
            else
              1649999999999999
          else
            if i < 167 then
              1659999999999999
            else
              1669999999999999
      else
        if i < 172 then
          if i < 170 then
            if i < 169 then
              1679999999999999
            else
              1689999999999999
          else
            if i < 171 then
              1699999999999999
            else
              1709999999999999
        else
          if i < 174 then
            if i < 173 then
              1719999999999999
            else
              1729999999999999
          else
            if i < 175 then
              1739999999999999
            else
              1749999999999999
    else
      if i < 184 then
        if i < 180 then
          if i < 178 then
            if i < 177 then
              1759999999999999
            else
              1769999999999999
          else
            if i < 179 then
              1779999999999999
            else
              1789999999999999
        else
          if i < 182 then
            if i < 181 then
              1799999999999999
            else
              1809999999999999
          else
            if i < 183 then
              1819999999999999
            else
              1829999999999999
      else
        if i < 188 then
          if i < 186 then
            if i < 185 then
              1839999999999999
            else
              1849999999999999
          else
            if i < 187 then
              1859999999999999
            else
              1869999999999999
        else
          if i < 190 then
            if i < 189 then
              1879999999999999
            else
              1889999999999999
          else
            if i < 191 then
              1899999999999999
            else
              1909999999999999

private theorem balancedGain125Cap115_0128_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0128 (128+j.val) = gainNode 125 115 (128+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0192 (i : ℕ) : ℕ :=
  if i < 224 then
    if i < 208 then
      if i < 200 then
        if i < 196 then
          if i < 194 then
            if i < 193 then
              1919999999999999
            else
              1929999999999999
          else
            if i < 195 then
              1939999999999999
            else
              1949999999999999
        else
          if i < 198 then
            if i < 197 then
              1959999999999999
            else
              1969999999999999
          else
            if i < 199 then
              1979999999999999
            else
              1989999999999999
      else
        if i < 204 then
          if i < 202 then
            if i < 201 then
              1999999999999999
            else
              2009999999999999
          else
            if i < 203 then
              2019999999999999
            else
              2029999999999999
        else
          if i < 206 then
            if i < 205 then
              2039999999999999
            else
              2049999999999999
          else
            if i < 207 then
              2059999999999999
            else
              2069999999999999
    else
      if i < 216 then
        if i < 212 then
          if i < 210 then
            if i < 209 then
              2079999999999999
            else
              2089999999999999
          else
            if i < 211 then
              2099999999999999
            else
              2109999999999999
        else
          if i < 214 then
            if i < 213 then
              2119999999999999
            else
              2129999999999999
          else
            if i < 215 then
              2139999999999999
            else
              2149999999999999
      else
        if i < 220 then
          if i < 218 then
            if i < 217 then
              2159999999999999
            else
              2169999999999999
          else
            if i < 219 then
              2179999999999999
            else
              2189999999999999
        else
          if i < 222 then
            if i < 221 then
              2199999999999999
            else
              2209999999999999
          else
            if i < 223 then
              2219999999999999
            else
              2229999999999999
  else
    if i < 240 then
      if i < 232 then
        if i < 228 then
          if i < 226 then
            if i < 225 then
              2239999999999999
            else
              2249999999999999
          else
            if i < 227 then
              2259999999999999
            else
              2269999999999999
        else
          if i < 230 then
            if i < 229 then
              2279999999999999
            else
              2289999999999999
          else
            if i < 231 then
              2299999999999999
            else
              2309999999999999
      else
        if i < 236 then
          if i < 234 then
            if i < 233 then
              2319999999999999
            else
              2329999999999999
          else
            if i < 235 then
              2339999999999999
            else
              2349999999999999
        else
          if i < 238 then
            if i < 237 then
              2359999999999999
            else
              2369999999999999
          else
            if i < 239 then
              2379999999999999
            else
              2389999999999999
    else
      if i < 248 then
        if i < 244 then
          if i < 242 then
            if i < 241 then
              2399999999999999
            else
              2409999999999999
          else
            if i < 243 then
              2419999999999999
            else
              2429999999999999
        else
          if i < 246 then
            if i < 245 then
              2439999999999999
            else
              2449999999999999
          else
            if i < 247 then
              2459999999999999
            else
              2469999999999999
      else
        if i < 252 then
          if i < 250 then
            if i < 249 then
              2479999999999999
            else
              2489999999999999
          else
            if i < 251 then
              2499999999999999
            else
              2509999999999999
        else
          if i < 254 then
            if i < 253 then
              2519999999999999
            else
              2529999999999999
          else
            if i < 255 then
              2539999999999999
            else
              2549999999999999

private theorem balancedGain125Cap115_0192_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0192 (192+j.val) = gainNode 125 115 (192+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0256 (i : ℕ) : ℕ :=
  if i < 288 then
    if i < 272 then
      if i < 264 then
        if i < 260 then
          if i < 258 then
            if i < 257 then
              2559999999999999
            else
              2569999999999999
          else
            if i < 259 then
              2579999999999999
            else
              2589999999999999
        else
          if i < 262 then
            if i < 261 then
              2599999999999999
            else
              2609999999999999
          else
            if i < 263 then
              2619999999999999
            else
              2629999999999999
      else
        if i < 268 then
          if i < 266 then
            if i < 265 then
              2639999999999999
            else
              2649999999999999
          else
            if i < 267 then
              2659999999999999
            else
              2669999999999999
        else
          if i < 270 then
            if i < 269 then
              2679999999999999
            else
              2689999999999999
          else
            if i < 271 then
              2699999999999999
            else
              2709999999999999
    else
      if i < 280 then
        if i < 276 then
          if i < 274 then
            if i < 273 then
              2719999999999999
            else
              2729999999999999
          else
            if i < 275 then
              2739999999999999
            else
              2749999999999999
        else
          if i < 278 then
            if i < 277 then
              2759999999999999
            else
              2769999999999999
          else
            if i < 279 then
              2779999999999999
            else
              2789999999999999
      else
        if i < 284 then
          if i < 282 then
            if i < 281 then
              2799999999999999
            else
              2809999999999999
          else
            if i < 283 then
              2819999999999999
            else
              2829999999999999
        else
          if i < 286 then
            if i < 285 then
              2839999999999999
            else
              2849999999999999
          else
            if i < 287 then
              2859999999999999
            else
              2869999999999999
  else
    if i < 304 then
      if i < 296 then
        if i < 292 then
          if i < 290 then
            if i < 289 then
              2879999999999999
            else
              2889999999999999
          else
            if i < 291 then
              2899999999999999
            else
              2909999999999999
        else
          if i < 294 then
            if i < 293 then
              2919999999999999
            else
              2929999999999999
          else
            if i < 295 then
              2939999999999999
            else
              2949999999999999
      else
        if i < 300 then
          if i < 298 then
            if i < 297 then
              2959999999999999
            else
              2969999999999999
          else
            if i < 299 then
              2979999999999999
            else
              2989999999999999
        else
          if i < 302 then
            if i < 301 then
              2999999999999999
            else
              3009999999999999
          else
            if i < 303 then
              3019999999999999
            else
              3029999999999999
    else
      if i < 312 then
        if i < 308 then
          if i < 306 then
            if i < 305 then
              3039999999999999
            else
              3049999999999999
          else
            if i < 307 then
              3059999999999999
            else
              3069999999999999
        else
          if i < 310 then
            if i < 309 then
              3079999999999999
            else
              3089999999999999
          else
            if i < 311 then
              3099999999999999
            else
              3109999999999999
      else
        if i < 316 then
          if i < 314 then
            if i < 313 then
              3119999999999999
            else
              3129999999999999
          else
            if i < 315 then
              3139999999999999
            else
              3149999999999999
        else
          if i < 318 then
            if i < 317 then
              3159999999999999
            else
              3169999999999999
          else
            if i < 319 then
              3179999999999999
            else
              3189999999999999

private theorem balancedGain125Cap115_0256_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0256 (256+j.val) = gainNode 125 115 (256+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0320 (i : ℕ) : ℕ :=
  if i < 352 then
    if i < 336 then
      if i < 328 then
        if i < 324 then
          if i < 322 then
            if i < 321 then
              3199999999999999
            else
              3209999999999999
          else
            if i < 323 then
              3219999999999999
            else
              3229999999999999
        else
          if i < 326 then
            if i < 325 then
              3239999999999999
            else
              3249999999999999
          else
            if i < 327 then
              3259999999999999
            else
              3269999999999999
      else
        if i < 332 then
          if i < 330 then
            if i < 329 then
              3279999999999999
            else
              3289999999999999
          else
            if i < 331 then
              3299999999999999
            else
              3309999999999999
        else
          if i < 334 then
            if i < 333 then
              3319999999999999
            else
              3329999999999999
          else
            if i < 335 then
              3339999999999999
            else
              3349999999999999
    else
      if i < 344 then
        if i < 340 then
          if i < 338 then
            if i < 337 then
              3359999999999999
            else
              3369999999999999
          else
            if i < 339 then
              3379999999999999
            else
              3389999999999999
        else
          if i < 342 then
            if i < 341 then
              3399999999999999
            else
              3409999999999999
          else
            if i < 343 then
              3419999999999999
            else
              3429999999999999
      else
        if i < 348 then
          if i < 346 then
            if i < 345 then
              3439999999999999
            else
              3449999999999999
          else
            if i < 347 then
              3459999999999999
            else
              3469999999999999
        else
          if i < 350 then
            if i < 349 then
              3479999999999999
            else
              3489999999999999
          else
            if i < 351 then
              3499999999999999
            else
              3509999999999999
  else
    if i < 368 then
      if i < 360 then
        if i < 356 then
          if i < 354 then
            if i < 353 then
              3519999999999999
            else
              3529999999999999
          else
            if i < 355 then
              3539999999999999
            else
              3549999999999999
        else
          if i < 358 then
            if i < 357 then
              3559999999999999
            else
              3569999999999999
          else
            if i < 359 then
              3579999999999999
            else
              3589999999999999
      else
        if i < 364 then
          if i < 362 then
            if i < 361 then
              3599999999999999
            else
              3609999999999999
          else
            if i < 363 then
              3619999999999999
            else
              3629999999999999
        else
          if i < 366 then
            if i < 365 then
              3639999999999999
            else
              3649999999999999
          else
            if i < 367 then
              3659999999999999
            else
              3669999999999999
    else
      if i < 376 then
        if i < 372 then
          if i < 370 then
            if i < 369 then
              3679999999999999
            else
              3689999999999999
          else
            if i < 371 then
              3699999999999999
            else
              3709999999999999
        else
          if i < 374 then
            if i < 373 then
              3719999999999999
            else
              3729999999999999
          else
            if i < 375 then
              3739999999999999
            else
              3749999999999999
      else
        if i < 380 then
          if i < 378 then
            if i < 377 then
              3759999999999999
            else
              3769999999999999
          else
            if i < 379 then
              3779999999999999
            else
              3789999999999999
        else
          if i < 382 then
            if i < 381 then
              3799999999999999
            else
              3809999999999999
          else
            if i < 383 then
              3819999999999999
            else
              3829999999999999

private theorem balancedGain125Cap115_0320_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0320 (320+j.val) = gainNode 125 115 (320+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0384 (i : ℕ) : ℕ :=
  if i < 416 then
    if i < 400 then
      if i < 392 then
        if i < 388 then
          if i < 386 then
            if i < 385 then
              3839999999999999
            else
              3849999999999999
          else
            if i < 387 then
              3859999999999999
            else
              3869999999999999
        else
          if i < 390 then
            if i < 389 then
              3879999999999999
            else
              3889999999999999
          else
            if i < 391 then
              3899999999999999
            else
              3909999999999999
      else
        if i < 396 then
          if i < 394 then
            if i < 393 then
              3919999999999999
            else
              3929999999999999
          else
            if i < 395 then
              3939999999999999
            else
              3949999999999999
        else
          if i < 398 then
            if i < 397 then
              3959999999999999
            else
              3969999999999999
          else
            if i < 399 then
              3979999999999999
            else
              3989999999999999
    else
      if i < 408 then
        if i < 404 then
          if i < 402 then
            if i < 401 then
              3999999999999999
            else
              4009999999999999
          else
            if i < 403 then
              4019999999999999
            else
              4029999999999999
        else
          if i < 406 then
            if i < 405 then
              4039999999999999
            else
              4049999999999999
          else
            if i < 407 then
              4059999999999999
            else
              4069999999999999
      else
        if i < 412 then
          if i < 410 then
            if i < 409 then
              4079999999999999
            else
              4089999999999999
          else
            if i < 411 then
              4099999999999999
            else
              4109999999999999
        else
          if i < 414 then
            if i < 413 then
              4119999999999999
            else
              4129999999999999
          else
            if i < 415 then
              4139999999999999
            else
              4149999999999999
  else
    if i < 432 then
      if i < 424 then
        if i < 420 then
          if i < 418 then
            if i < 417 then
              4159999999999999
            else
              4169999999999999
          else
            if i < 419 then
              4179999999999999
            else
              4189999999999999
        else
          if i < 422 then
            if i < 421 then
              4199999999999999
            else
              4209999999999999
          else
            if i < 423 then
              4219999999999999
            else
              4229999999999999
      else
        if i < 428 then
          if i < 426 then
            if i < 425 then
              4239999999999999
            else
              4249999999999999
          else
            if i < 427 then
              4259999999999999
            else
              4269999999999999
        else
          if i < 430 then
            if i < 429 then
              4279999999999999
            else
              4289999999999999
          else
            if i < 431 then
              4299999999999999
            else
              4309999999999999
    else
      if i < 440 then
        if i < 436 then
          if i < 434 then
            if i < 433 then
              4319999999999999
            else
              4329999999999999
          else
            if i < 435 then
              4339999999999999
            else
              4349999999999999
        else
          if i < 438 then
            if i < 437 then
              4359999999999999
            else
              4369999999999999
          else
            if i < 439 then
              4379999999999999
            else
              4389999999999999
      else
        if i < 444 then
          if i < 442 then
            if i < 441 then
              4399999999999999
            else
              4409999999999999
          else
            if i < 443 then
              4419999999999999
            else
              4429999999999999
        else
          if i < 446 then
            if i < 445 then
              4439999999999999
            else
              4449999999999999
          else
            if i < 447 then
              4459999999999999
            else
              4469999999999999

private theorem balancedGain125Cap115_0384_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0384 (384+j.val) = gainNode 125 115 (384+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0448 (i : ℕ) : ℕ :=
  if i < 480 then
    if i < 464 then
      if i < 456 then
        if i < 452 then
          if i < 450 then
            if i < 449 then
              4479999999999999
            else
              4489999999999999
          else
            if i < 451 then
              4499999999999999
            else
              4509999999999999
        else
          if i < 454 then
            if i < 453 then
              4519999999999999
            else
              4529999999999999
          else
            if i < 455 then
              4539999999999999
            else
              4549999999999999
      else
        if i < 460 then
          if i < 458 then
            if i < 457 then
              4559999999999999
            else
              4569999999999999
          else
            if i < 459 then
              4579999999999999
            else
              4589999999999999
        else
          if i < 462 then
            if i < 461 then
              4599999999999999
            else
              4609999999999999
          else
            if i < 463 then
              4619999999999999
            else
              4629999999999999
    else
      if i < 472 then
        if i < 468 then
          if i < 466 then
            if i < 465 then
              4639999999999999
            else
              4649999999999999
          else
            if i < 467 then
              4659999999999999
            else
              4669999999999999
        else
          if i < 470 then
            if i < 469 then
              4679999999999999
            else
              4689999999999999
          else
            if i < 471 then
              4699999999999999
            else
              4709999999999999
      else
        if i < 476 then
          if i < 474 then
            if i < 473 then
              4719999999999999
            else
              4729999999999999
          else
            if i < 475 then
              4739999999999999
            else
              4749999999999999
        else
          if i < 478 then
            if i < 477 then
              4759999999999999
            else
              4769999999999999
          else
            if i < 479 then
              4779999999999999
            else
              4789999999999999
  else
    if i < 496 then
      if i < 488 then
        if i < 484 then
          if i < 482 then
            if i < 481 then
              4799999999999999
            else
              4809999999999999
          else
            if i < 483 then
              4819999999999999
            else
              4829999999999999
        else
          if i < 486 then
            if i < 485 then
              4839999999999999
            else
              4849999999999999
          else
            if i < 487 then
              4859999999999999
            else
              4869999999999999
      else
        if i < 492 then
          if i < 490 then
            if i < 489 then
              4879999999999999
            else
              4889999999999999
          else
            if i < 491 then
              4899999999999999
            else
              4909999999999999
        else
          if i < 494 then
            if i < 493 then
              4919999999999999
            else
              4929999999999999
          else
            if i < 495 then
              4939999999999999
            else
              4949999999999999
    else
      if i < 504 then
        if i < 500 then
          if i < 498 then
            if i < 497 then
              4959999999999999
            else
              4969999999999999
          else
            if i < 499 then
              4979999999999999
            else
              4989999999999999
        else
          if i < 502 then
            if i < 501 then
              4999999999999999
            else
              5009999999999999
          else
            if i < 503 then
              5019999999999999
            else
              5029999999999999
      else
        if i < 508 then
          if i < 506 then
            if i < 505 then
              5039999999999999
            else
              5049999999999999
          else
            if i < 507 then
              5059999999999999
            else
              5069999999999999
        else
          if i < 510 then
            if i < 509 then
              5079999999999999
            else
              5089999999999999
          else
            if i < 511 then
              5099999999999999
            else
              5109999999999999

private theorem balancedGain125Cap115_0448_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0448 (448+j.val) = gainNode 125 115 (448+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0512 (i : ℕ) : ℕ :=
  if i < 544 then
    if i < 528 then
      if i < 520 then
        if i < 516 then
          if i < 514 then
            if i < 513 then
              5119999999999999
            else
              5129999999999999
          else
            if i < 515 then
              5139999999999999
            else
              5149999999999999
        else
          if i < 518 then
            if i < 517 then
              5159999999999999
            else
              5169999999999999
          else
            if i < 519 then
              5179999999999999
            else
              5189999999999999
      else
        if i < 524 then
          if i < 522 then
            if i < 521 then
              5199999999999999
            else
              5209999999999999
          else
            if i < 523 then
              5219999999999999
            else
              5229999999999999
        else
          if i < 526 then
            if i < 525 then
              5239999999999999
            else
              5249999999999999
          else
            if i < 527 then
              5259999999999999
            else
              5269999999999999
    else
      if i < 536 then
        if i < 532 then
          if i < 530 then
            if i < 529 then
              5279999999999999
            else
              5289999999999999
          else
            if i < 531 then
              5299999999999999
            else
              5309999999999999
        else
          if i < 534 then
            if i < 533 then
              5319999999999999
            else
              5329999999999999
          else
            if i < 535 then
              5339999999999999
            else
              5349999999999999
      else
        if i < 540 then
          if i < 538 then
            if i < 537 then
              5359999999999999
            else
              5369999999999999
          else
            if i < 539 then
              5379999999999999
            else
              5389999999999999
        else
          if i < 542 then
            if i < 541 then
              5399999999999999
            else
              5409999999999999
          else
            if i < 543 then
              5419999999999999
            else
              5429999999999999
  else
    if i < 560 then
      if i < 552 then
        if i < 548 then
          if i < 546 then
            if i < 545 then
              5439999999999999
            else
              5449999999999999
          else
            if i < 547 then
              5459999999999999
            else
              5469999999999999
        else
          if i < 550 then
            if i < 549 then
              5479999999999999
            else
              5489999999999999
          else
            if i < 551 then
              5499999999999999
            else
              5509999999999999
      else
        if i < 556 then
          if i < 554 then
            if i < 553 then
              5519999999999999
            else
              5529999999999999
          else
            if i < 555 then
              5539999999999999
            else
              5549999999999999
        else
          if i < 558 then
            if i < 557 then
              5559999999999999
            else
              5569999999999999
          else
            if i < 559 then
              5579999999999999
            else
              5589999999999999
    else
      if i < 568 then
        if i < 564 then
          if i < 562 then
            if i < 561 then
              5599999999999999
            else
              5609999999999999
          else
            if i < 563 then
              5619999999999999
            else
              5629999999999999
        else
          if i < 566 then
            if i < 565 then
              5639999999999999
            else
              5649999999999999
          else
            if i < 567 then
              5659999999999999
            else
              5669999999999999
      else
        if i < 572 then
          if i < 570 then
            if i < 569 then
              5679999999999999
            else
              5689999999999999
          else
            if i < 571 then
              5699999999999999
            else
              5709999999999999
        else
          if i < 574 then
            if i < 573 then
              5719999999999999
            else
              5729999999999999
          else
            if i < 575 then
              5739999999999999
            else
              5749999999999999

private theorem balancedGain125Cap115_0512_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0512 (512+j.val) = gainNode 125 115 (512+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0576 (i : ℕ) : ℕ :=
  if i < 608 then
    if i < 592 then
      if i < 584 then
        if i < 580 then
          if i < 578 then
            if i < 577 then
              5759999999999999
            else
              5769999999999999
          else
            if i < 579 then
              5779999999999999
            else
              5789999999999999
        else
          if i < 582 then
            if i < 581 then
              5799999999999999
            else
              5809999999999999
          else
            if i < 583 then
              5819999999999999
            else
              5829999999999999
      else
        if i < 588 then
          if i < 586 then
            if i < 585 then
              5839999999999999
            else
              5849999999999999
          else
            if i < 587 then
              5859999999999999
            else
              5869999999999999
        else
          if i < 590 then
            if i < 589 then
              5879999999999999
            else
              5889999999999999
          else
            if i < 591 then
              5899999999999999
            else
              5909999999999999
    else
      if i < 600 then
        if i < 596 then
          if i < 594 then
            if i < 593 then
              5919999999999999
            else
              5929999999999999
          else
            if i < 595 then
              5939999999999999
            else
              5949999999999999
        else
          if i < 598 then
            if i < 597 then
              5959999999999999
            else
              5969999999999999
          else
            if i < 599 then
              5979999999999999
            else
              5989999999999999
      else
        if i < 604 then
          if i < 602 then
            if i < 601 then
              5999999999999999
            else
              6009999999999999
          else
            if i < 603 then
              6019999999999999
            else
              6029999999999999
        else
          if i < 606 then
            if i < 605 then
              6039999999999999
            else
              6049999999999999
          else
            if i < 607 then
              6059999999999999
            else
              6069999999999999
  else
    if i < 624 then
      if i < 616 then
        if i < 612 then
          if i < 610 then
            if i < 609 then
              6079999999999999
            else
              6089999999999999
          else
            if i < 611 then
              6099999999999999
            else
              6109999999999999
        else
          if i < 614 then
            if i < 613 then
              6119999999999999
            else
              6129999999999999
          else
            if i < 615 then
              6139999999999999
            else
              6149999999999999
      else
        if i < 620 then
          if i < 618 then
            if i < 617 then
              6159999999999999
            else
              6169999999999999
          else
            if i < 619 then
              6179999999999999
            else
              6189999999999999
        else
          if i < 622 then
            if i < 621 then
              6199999999999999
            else
              6209999999999999
          else
            if i < 623 then
              6219999999999999
            else
              6229999999999999
    else
      if i < 632 then
        if i < 628 then
          if i < 626 then
            if i < 625 then
              6239999999999999
            else
              6249999999999999
          else
            if i < 627 then
              6259999999999999
            else
              6269999999999999
        else
          if i < 630 then
            if i < 629 then
              6279999999999999
            else
              6289999999999999
          else
            if i < 631 then
              6299999999999998
            else
              6309999999999998
      else
        if i < 636 then
          if i < 634 then
            if i < 633 then
              6319999999999998
            else
              6329999999999998
          else
            if i < 635 then
              6339999999999997
            else
              6349999999999997
        else
          if i < 638 then
            if i < 637 then
              6359999999999997
            else
              6369999999999996
          else
            if i < 639 then
              6379999999999996
            else
              6389999999999995

private theorem balancedGain125Cap115_0576_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0576 (576+j.val) = gainNode 125 115 (576+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0640 (i : ℕ) : ℕ :=
  if i < 672 then
    if i < 656 then
      if i < 648 then
        if i < 644 then
          if i < 642 then
            if i < 641 then
              6399999999999994
            else
              6409999999999993
          else
            if i < 643 then
              6419999999999992
            else
              6429999999999991
        else
          if i < 646 then
            if i < 645 then
              6439999999999989
            else
              6449999999999988
          else
            if i < 647 then
              6459999999999986
            else
              6469999999999983
      else
        if i < 652 then
          if i < 650 then
            if i < 649 then
              6479999999999981
            else
              6489999999999977
          else
            if i < 651 then
              6499999999999974
            else
              6509999999999969
        else
          if i < 654 then
            if i < 653 then
              6519999999999964
            else
              6529999999999959
          else
            if i < 655 then
              6539999999999952
            else
              6549999999999944
    else
      if i < 664 then
        if i < 660 then
          if i < 658 then
            if i < 657 then
              6559999999999935
            else
              6569999999999924
          else
            if i < 659 then
              6579999999999912
            else
              6589999999999898
        else
          if i < 662 then
            if i < 661 then
              6599999999999881
            else
              6609999999999862
          else
            if i < 663 then
              6619999999999839
            else
              6629999999999813
      else
        if i < 668 then
          if i < 666 then
            if i < 665 then
              6639999999999783
            else
              6649999999999749
          else
            if i < 667 then
              6659999999999708
            else
              6669999999999662
        else
          if i < 670 then
            if i < 669 then
              6679999999999608
            else
              6689999999999545
          else
            if i < 671 then
              6699999999999473
            else
              6709999999999390
  else
    if i < 688 then
      if i < 680 then
        if i < 676 then
          if i < 674 then
            if i < 673 then
              6719999999999293
            else
              6729999999999181
          else
            if i < 675 then
              6739999999999053
            else
              6749999999998904
        else
          if i < 678 then
            if i < 677 then
              6759999999998732
            else
              6769999999998534
          else
            if i < 679 then
              6779999999998305
            else
              6789999999998042
      else
        if i < 684 then
          if i < 682 then
            if i < 681 then
              6799999999997738
            else
              6809999999997388
          else
            if i < 683 then
              6819999999996984
            else
              6829999999996519
        else
          if i < 686 then
            if i < 685 then
              6839999999995985
            else
              6849999999995369
          else
            if i < 687 then
              6859999999994661
            else
              6869999999993846
    else
      if i < 696 then
        if i < 692 then
          if i < 690 then
            if i < 689 then
              6879999999992909
            else
              6889999999991833
          else
            if i < 691 then
              6899999999990596
            else
              6909999999989175
        else
          if i < 694 then
            if i < 693 then
              6919999999987544
            else
              6929999999985672
          else
            if i < 695 then
              6939999999983523
            else
              6949999999981058
      else
        if i < 700 then
          if i < 698 then
            if i < 697 then
              6959999999978232
            else
              6969999999974992
          else
            if i < 699 then
              6979999999971279
            else
              6989999999967026
        else
          if i < 702 then
            if i < 701 then
              6999999999962155
            else
              7009999999956578
          else
            if i < 703 then
              7019999999950195
            else
              7029999999942893

private theorem balancedGain125Cap115_0640_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0640 (640+j.val) = gainNode 125 115 (640+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0704 (i : ℕ) : ℕ :=
  if i < 736 then
    if i < 720 then
      if i < 712 then
        if i < 708 then
          if i < 706 then
            if i < 705 then
              7039999999934541
            else
              7049999999924992
          else
            if i < 707 then
              7059999999914078
            else
              7069999999901607
        else
          if i < 710 then
            if i < 709 then
              7079999999887363
            else
              7089999999871098
          else
            if i < 711 then
              7099999999852531
            else
              7109999999831345
      else
        if i < 716 then
          if i < 714 then
            if i < 713 then
              7119999999807177
            else
              7129999999779616
          else
            if i < 715 then
              7139999999748198
            else
              7149999999712392
        else
          if i < 718 then
            if i < 717 then
              7159999999671601
            else
              7169999999625145
          else
            if i < 719 then
              7179999999572255
            else
              7189999999512059
    else
      if i < 728 then
        if i < 724 then
          if i < 722 then
            if i < 721 then
              7199999999443571
            else
              7209999999365674
          else
            if i < 723 then
              7219999999277103
            else
              7229999999176431
        else
          if i < 726 then
            if i < 725 then
              7239999999062040
            else
              7249999998932105
          else
            if i < 727 then
              7259999998784560
            else
              7269999998617075
      else
        if i < 732 then
          if i < 730 then
            if i < 729 then
              7279999998427016
            else
              7289999998211414
          else
            if i < 731 then
              7299999997966913
            else
              7309999997689734
        else
          if i < 734 then
            if i < 733 then
              7319999997375610
            else
              7329999997019735
          else
            if i < 735 then
              7339999996616694
            else
              7349999996160384
  else
    if i < 752 then
      if i < 744 then
        if i < 740 then
          if i < 738 then
            if i < 737 then
              7359999995643936
            else
              7369999995059617
          else
            if i < 739 then
              7379999994398727
            else
              7389999993651477
        else
          if i < 742 then
            if i < 741 then
              7399999992806864
            else
              7409999991852516
          else
            if i < 743 then
              7419999990774536
            else
              7429999989557310
      else
        if i < 748 then
          if i < 746 then
            if i < 745 then
              7439999988183308
            else
              7449999986632854
          else
            if i < 747 then
              7459999984883869
            else
              7469999982911591
        else
          if i < 750 then
            if i < 749 then
              7479999980688253
            else
              7489999978182733
          else
            if i < 751 then
              7499999975360163
            else
              7509999972181487
    else
      if i < 760 then
        if i < 756 then
          if i < 754 then
            if i < 753 then
              7519999968602977
            else
              7529999964575693
          else
            if i < 755 then
              7539999960044877
            else
              7549999954949290
        else
          if i < 758 then
            if i < 757 then
              7559999949220463
            else
              7569999942781878
          else
            if i < 759 then
              7579999935548046
            else
              7589999927423498
      else
        if i < 764 then
          if i < 762 then
            if i < 761 then
              7599999918301652
            else
              7609999908063568
          else
            if i < 763 then
              7619999896576563
            else
              7629999883692676
        else
          if i < 766 then
            if i < 765 then
              7639999869246974
            else
              7649999853055669
          else
            if i < 767 then
              7659999834914044
            else
              7669999814594152

private theorem balancedGain125Cap115_0704_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0704 (704+j.val) = gainNode 125 115 (704+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0768 (i : ℕ) : ℕ :=
  if i < 800 then
    if i < 784 then
      if i < 776 then
        if i < 772 then
          if i < 770 then
            if i < 769 then
              7679999791842277
            else
              7689999766376128
          else
            if i < 771 then
              7699999737881737
            else
              7709999706010041
        else
          if i < 774 then
            if i < 773 then
              7719999670373106
            else
              7729999630539961
          else
            if i < 775 then
              7739999586032012
            else
              7749999536317982
      else
        if i < 780 then
          if i < 778 then
            if i < 777 then
              7759999480808339
            else
              7769999418849165
          else
            if i < 779 then
              7779999349715407
            else
              7789999272603451
        else
          if i < 782 then
            if i < 781 then
              7799999186622964
            else
              7809999090787923
          else
            if i < 783 then
              7819998984006762
            else
              7829998865071560
    else
      if i < 792 then
        if i < 788 then
          if i < 786 then
            if i < 785 then
              7839998732646170
            else
              7849998585253202
          else
            if i < 787 then
              7859998421259751
            else
              7869998238861756
        else
          if i < 790 then
            if i < 789 then
              7879998036066874
            else
              7889997810675730
          else
            if i < 791 then
              7899997560261398
            else
              7909997282146965
      else
        if i < 796 then
          if i < 794 then
            if i < 793 then
              7919996973381008
            else
              7929996630710795
          else
            if i < 795 then
              7939996250553031
            else
              7949995828961926
        else
          if i < 798 then
            if i < 797 then
              7959995361594360
            else
              7969994843671908
          else
            if i < 799 then
              7979994269939461
            else
              7989993634620158
  else
    if i < 816 then
      if i < 808 then
        if i < 804 then
          if i < 802 then
            if i < 801 then
              7999992931366330
            else
              8009992153206131
          else
            if i < 803 then
              8019991292485512
            else
              8029990340805165
        else
          if i < 806 then
            if i < 805 then
              8039989288952036
            else
              8049988126824985
          else
            if i < 807 then
              8059986843354142
            else
              8069985426413467
      else
        if i < 812 then
          if i < 810 then
            if i < 809 then
              8079983862726009
            else
              8089982137761303
          else
            if i < 811 then
              8099980235624324
            else
              8109978138935385
        else
          if i < 814 then
            if i < 813 then
              8119975828700306
            else
              8129973284170160
          else
            if i < 815 then
              8139970482689865
            else
              8149967399534816
    else
      if i < 824 then
        if i < 820 then
          if i < 818 then
            if i < 817 then
              8159964007734754
            else
              8169960277883977
          else
            if i < 819 then
              8179956177936985
            else
              8189951672988585
        else
          if i < 822 then
            if i < 821 then
              8199946725037431
            else
              8209941292731941
          else
            if i < 823 then
              8219935331097456
            else
              8229928791243478
      else
        if i < 828 then
          if i < 826 then
            if i < 825 then
              8239921620049758
            else
              8249913759829951
          else
            if i < 827 then
              8259905147971513
            else
              8269895716550453
        else
          if i < 830 then
            if i < 829 then
              8279885391919511
            else
              8289874094268269
          else
            if i < 831 then
              8299861737153675
            else
              8309848226999390

private theorem balancedGain125Cap115_0768_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0768 (768+j.val) = gainNode 125 115 (768+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0832 (i : ℕ) : ℕ :=
  if i < 864 then
    if i < 848 then
      if i < 840 then
        if i < 836 then
          if i < 834 then
            if i < 833 then
              8319833462562347
            else
              8329817334364853
          else
            if i < 835 then
              8339799724090545
            else
              8349780503942466
        else
          if i < 838 then
            if i < 837 then
              8359759535961513
            else
              8369736671303483
          else
            if i < 839 then
              8379711749472937
            else
              8389684597512090
      else
        if i < 844 then
          if i < 842 then
            if i < 841 then
              8399655029142955
            else
              8409622843860967
          else
            if i < 843 then
              8419587825978361
            else
              8429549743615607
        else
          if i < 846 then
            if i < 845 then
              8439508347639257
            else
              8449463370544641
          else
            if i < 847 then
              8459414525281935
            else
              8469361504024212
    else
      if i < 856 then
        if i < 852 then
          if i < 850 then
            if i < 849 then
              8479303976876247
            else
              8489241590522958
          else
            if i < 851 then
              8499173966816562
            else
              8509100701301712
        else
          if i < 854 then
            if i < 853 then
              8519021361678102
            else
              8528935486200272
          else
            if i < 855 then
              8538842582014648
            else
              8548742123434127
      else
        if i < 860 then
          if i < 858 then
            if i < 857 then
              8558633550150900
            else
              8568516265388565
          else
            if i < 859 then
              8578389633994986
            else
              8588252980477847
        else
          if i < 862 then
            if i < 861 then
              8598105586985298
            else
              8607946691234651
          else
            if i < 863 then
              8617775484392639
            else
              8627591108911387
  else
    if i < 880 then
      if i < 872 then
        if i < 868 then
          if i < 866 then
            if i < 865 then
              8637392656324873
            else
              8647179165011377
          else
            if i < 867 then
              8656949617928145
            else
              8666702940325285
        else
          if i < 870 then
            if i < 869 then
              8676437997446721
            else
              8686153592226914
          else
            if i < 871 then
              8695848462992931
            else
              8705521281182400
      else
        if i < 876 then
          if i < 874 then
            if i < 873 then
              8715170649088845
            else
              8724795097646878
          else
            if i < 875 then
              8734393084270772
            else
              8743962990760935
        else
          if i < 878 then
            if i < 877 then
              8753503121293894
            else
              8763011700512421
          else
            if i < 879 then
              8772486871733508
            else
              8781926695292945
    else
      if i < 888 then
        if i < 884 then
          if i < 882 then
            if i < 881 then
              8791329147046244
            else
              8800692117046713
          else
            if i < 883 then
              8810013408422375
            else
              8819290736474368
        else
          if i < 886 then
            if i < 885 then
              8828521728020294
            else
              8837703921006738
          else
            if i < 887 then
              8846834764415831
            else
              8855911618491313
      else
        if i < 892 then
          if i < 890 then
            if i < 889 then
              8864931755309936
            else
              8873892359724363
          else
            if i < 891 then
              8882790530703807
            else
              8891623283098607
        else
          if i < 894 then
            if i < 893 then
              8900387549854651
            else
              8909080184703097
          else
            if i < 895 then
              8917697965350067
            else
              8926237597190065

private theorem balancedGain125Cap115_0832_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0832 (832+j.val) = gainNode 125 115 (832+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0896 (i : ℕ) : ℕ :=
  if i < 928 then
    if i < 912 then
      if i < 904 then
        if i < 900 then
          if i < 898 then
            if i < 897 then
              8934695717565532
            else
              8943068900593453
          else
            if i < 899 then
              8951353662577999
            else
              8959546468026023
        else
          if i < 902 then
            if i < 901 then
              8967643736279633
            else
              8975641848777191
          else
            if i < 903 then
              8983537156950781
            else
              8991325990764530
      else
        if i < 908 then
          if i < 906 then
            if i < 905 then
              8999004667894155
            else
              9006569503543655
          else
            if i < 907 then
              9014016820890289
            else
              9021342962143801
        else
          if i < 910 then
            if i < 909 then
              9028544300200333
            else
              9035617250865589
          else
            if i < 911 then
              9042558285615627
            else
              9049363944857194
    else
      if i < 920 then
        if i < 916 then
          if i < 914 then
            if i < 913 then
              9056030851642777
            else
              9062555725788644
          else
            if i < 915 then
              9068935398337038
            else
              9075166826296523
        else
          if i < 918 then
            if i < 917 then
              9081247107587291
            else
              9087173496111038
          else
            if i < 919 then
              9092943416858023
            else
              9098554480957090
      else
        if i < 924 then
          if i < 922 then
            if i < 921 then
              9104004500567920
            else
              9109291503508703
          else
            if i < 923 then
              9114413747506851
            else
              9119369733955441
        else
          if i < 926 then
            if i < 925 then
              9124158221053912
            else
              9128778236208240
          else
            if i < 927 then
              9133229087563520
            else
              9137510374540710
  else
    if i < 944 then
      if i < 936 then
        if i < 932 then
          if i < 930 then
            if i < 929 then
              9141621997249362
            else
              9145564164649567
          else
            if i < 931 then
              9149337401339237
            else
              9152942552847297
        else
          if i < 934 then
            if i < 933 then
              9156380789319442
            else
              9159653607490925
          else
            if i < 935 then
              9162762830850474
            else
              9165710607910790
      else
        if i < 940 then
          if i < 938 then
            if i < 937 then
              9168499408514348
            else
              9171132018118253
          else
            if i < 939 then
              9173611530018665
            else
              9175941335493838
        else
          if i < 942 then
            if i < 941 then
              9178125111864833
            else
              9180166808494429
          else
            if i < 943 then
              9182070630767487
            else
              9183841022119699
    else
      if i < 952 then
        if i < 948 then
          if i < 946 then
            if i < 945 then
              9185482644206104
            else
              9187000355325622
          else
            if i < 947 then
              9188399187242816
            else
              9189684320572731
        else
          if i < 950 then
            if i < 949 then
              9190861058918617
            else
              9191934801975105
          else
            if i < 951 then
              9192911017830608
            else
              9193795214721742
      else
        if i < 956 then
          if i < 954 then
            if i < 953 then
              9194592912509075
            else
              9195309614156919
          else
            if i < 955 then
              9195950777509747
            else
              9196521787663742
        else
          if i < 958 then
            if i < 957 then
              9197027930233484
            else
              9197474365810592
          else
            if i < 959 then
              9197866105902946
            else
              9198207990629674

private theorem balancedGain125Cap115_0896_eq : ∀ j : Fin 64,
    balancedGain125Cap115_0896 (896+j.val) = gainNode 125 115 (896+j.val) := by
  decide +kernel

private def balancedGain125Cap115_0960 (i : ℕ) : ℕ :=
  if i < 980 then
    if i < 970 then
      if i < 965 then
        if i < 962 then
          if i < 961 then
            9198504668428411
          else
            9198760578007355
        else
          if i < 963 then
            9198979932745477
          else
            if i < 964 then
              9199166707710284
            else
              9199324629424022
      else
        if i < 967 then
          if i < 966 then
            9199457168466895
          else
            9199567534960306
        else
          if i < 968 then
            9199658676925272
          else
            if i < 969 then
              9199733281461996
            else
              9199793778647142
    else
      if i < 975 then
        if i < 972 then
          if i < 971 then
            9199842347996973
          else
            9199880927298402
        else
          if i < 973 then
            9199911223567468
          else
            if i < 974 then
              9199934725857219
            else
              9199952719605602
      else
        if i < 977 then
          if i < 976 then
            9199966302189944
          else
            9199976399339076
        else
          if i < 978 then
            9199983782047654
          else
            if i < 979 then
              9199989083640598
            else
              9199992816648763
  else
    if i < 990 then
      if i < 985 then
        if i < 982 then
          if i < 981 then
            9199995389179926
          else
            9199997120501361
        else
          if i < 983 then
            9199998255590658
          else
            if i < 984 then
              9199998978458606
            else
              9199999424100213
      else
        if i < 987 then
          if i < 986 then
            9199999688984941
          else
            9199999840052847
        else
          if i < 988 then
            9199999922236720
          else
            if i < 989 then
              9199999964579154
            else
              9199999985055231
    else
      if i < 995 then
        if i < 992 then
          if i < 991 then
            9199999994244143
          else
            9199999998015035
        else
          if i < 993 then
            9199999999402849
          else
            if i < 994 then
              9199999999848917
            else
              9199999999969529
      else
        if i < 998 then
          if i < 996 then
            9199999999995491
          else
            if i < 997 then
              9199999999999574
            else
              9199999999999980
        else
          if i < 999 then
            9199999999999999
          else
            if i < 1000 then
              9199999999999999
            else
              9200000000000000

private theorem balancedGain125Cap115_0960_eq : ∀ j : Fin 41,
    balancedGain125Cap115_0960 (960+j.val) = gainNode 125 115 (960+j.val) := by
  decide +kernel

def balancedGain125Cap115 (i : ℕ) : ℕ :=
  if i < 64 then balancedGain125Cap115_0000 i else
  if i < 128 then balancedGain125Cap115_0064 i else
  if i < 192 then balancedGain125Cap115_0128 i else
  if i < 256 then balancedGain125Cap115_0192 i else
  if i < 320 then balancedGain125Cap115_0256 i else
  if i < 384 then balancedGain125Cap115_0320 i else
  if i < 448 then balancedGain125Cap115_0384 i else
  if i < 512 then balancedGain125Cap115_0448 i else
  if i < 576 then balancedGain125Cap115_0512 i else
  if i < 640 then balancedGain125Cap115_0576 i else
  if i < 704 then balancedGain125Cap115_0640 i else
  if i < 768 then balancedGain125Cap115_0704 i else
  if i < 832 then balancedGain125Cap115_0768 i else
  if i < 896 then balancedGain125Cap115_0832 i else
  if i < 960 then balancedGain125Cap115_0896 i else
  if i < 1001 then balancedGain125Cap115_0960 i else
  gainNode 125 115 i

theorem balancedGain125Cap115_eq_node (i : ℕ) : balancedGain125Cap115 i = gainNode 125 115 i := by
  unfold balancedGain125Cap115
  by_cases h0 : i < 64
  · rw [ite_eq_left h0]
    have h := balancedGain125Cap115_0000_eq ⟨i-0, by omega⟩
    have hAdd : 0+(i-0)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h0]
  by_cases h64 : i < 128
  · rw [ite_eq_left h64]
    have h := balancedGain125Cap115_0064_eq ⟨i-64, by omega⟩
    have hAdd : 64+(i-64)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h64]
  by_cases h128 : i < 192
  · rw [ite_eq_left h128]
    have h := balancedGain125Cap115_0128_eq ⟨i-128, by omega⟩
    have hAdd : 128+(i-128)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h128]
  by_cases h192 : i < 256
  · rw [ite_eq_left h192]
    have h := balancedGain125Cap115_0192_eq ⟨i-192, by omega⟩
    have hAdd : 192+(i-192)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h192]
  by_cases h256 : i < 320
  · rw [ite_eq_left h256]
    have h := balancedGain125Cap115_0256_eq ⟨i-256, by omega⟩
    have hAdd : 256+(i-256)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h256]
  by_cases h320 : i < 384
  · rw [ite_eq_left h320]
    have h := balancedGain125Cap115_0320_eq ⟨i-320, by omega⟩
    have hAdd : 320+(i-320)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h320]
  by_cases h384 : i < 448
  · rw [ite_eq_left h384]
    have h := balancedGain125Cap115_0384_eq ⟨i-384, by omega⟩
    have hAdd : 384+(i-384)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h384]
  by_cases h448 : i < 512
  · rw [ite_eq_left h448]
    have h := balancedGain125Cap115_0448_eq ⟨i-448, by omega⟩
    have hAdd : 448+(i-448)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h448]
  by_cases h512 : i < 576
  · rw [ite_eq_left h512]
    have h := balancedGain125Cap115_0512_eq ⟨i-512, by omega⟩
    have hAdd : 512+(i-512)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h512]
  by_cases h576 : i < 640
  · rw [ite_eq_left h576]
    have h := balancedGain125Cap115_0576_eq ⟨i-576, by omega⟩
    have hAdd : 576+(i-576)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h576]
  by_cases h640 : i < 704
  · rw [ite_eq_left h640]
    have h := balancedGain125Cap115_0640_eq ⟨i-640, by omega⟩
    have hAdd : 640+(i-640)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h640]
  by_cases h704 : i < 768
  · rw [ite_eq_left h704]
    have h := balancedGain125Cap115_0704_eq ⟨i-704, by omega⟩
    have hAdd : 704+(i-704)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h704]
  by_cases h768 : i < 832
  · rw [ite_eq_left h768]
    have h := balancedGain125Cap115_0768_eq ⟨i-768, by omega⟩
    have hAdd : 768+(i-768)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h768]
  by_cases h832 : i < 896
  · rw [ite_eq_left h832]
    have h := balancedGain125Cap115_0832_eq ⟨i-832, by omega⟩
    have hAdd : 832+(i-832)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h832]
  by_cases h896 : i < 960
  · rw [ite_eq_left h896]
    have h := balancedGain125Cap115_0896_eq ⟨i-896, by omega⟩
    have hAdd : 896+(i-896)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h896]
  by_cases h960 : i < 1001
  · rw [ite_eq_left h960]
    have h := balancedGain125Cap115_0960_eq ⟨i-960, by omega⟩
    have hAdd : 960+(i-960)=i := by omega
    simpa only [hAdd] using h
  rw [ite_eq_right h960]

end V8.RealModel.ScreenGrid
