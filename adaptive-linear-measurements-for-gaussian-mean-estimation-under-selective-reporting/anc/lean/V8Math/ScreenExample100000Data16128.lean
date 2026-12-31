import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows16128_16160 : List CellEndpoint := [
  ⟨2964122,3305263⟩,
  ⟨2964081,3305228⟩,
  ⟨2964040,3305194⟩,
  ⟨2963999,3305159⟩,
  ⟨2963957,3305124⟩,
  ⟨2963916,3305089⟩,
  ⟨2963875,3305055⟩,
  ⟨2963833,3305020⟩,
  ⟨2963792,3304985⟩,
  ⟨2963751,3304950⟩,
  ⟨2963710,3304916⟩,
  ⟨2963669,3304881⟩,
  ⟨2963627,3304846⟩,
  ⟨2963586,3304811⟩,
  ⟨2963545,3304777⟩,
  ⟨2963504,3304742⟩,
  ⟨2963462,3304707⟩,
  ⟨2963421,3304673⟩,
  ⟨2963380,3304638⟩,
  ⟨2963339,3304603⟩,
  ⟨2963297,3304568⟩,
  ⟨2963256,3304534⟩,
  ⟨2963215,3304499⟩,
  ⟨2963174,3304464⟩,
  ⟨2963133,3304430⟩,
  ⟨2963091,3304395⟩,
  ⟨2963050,3304360⟩,
  ⟨2963009,3304325⟩,
  ⟨2962968,3304291⟩,
  ⟨2962926,3304256⟩,
  ⟨2962885,3304221⟩,
  ⟨2962844,3304187⟩
]

theorem screenExample100000Block16128_16160 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16128 screenExample100000Boundary16160 screenExample100000Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16128 screenExample100000Rows16128_16160 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16160_16192 : List CellEndpoint := [
  ⟨2962803,3304152⟩,
  ⟨2962762,3304117⟩,
  ⟨2962720,3304083⟩,
  ⟨2962679,3304048⟩,
  ⟨2962638,3304013⟩,
  ⟨2962597,3303978⟩,
  ⟨2962556,3303944⟩,
  ⟨2962514,3303909⟩,
  ⟨2962473,3303874⟩,
  ⟨2962432,3303840⟩,
  ⟨2962391,3303805⟩,
  ⟨2962350,3303770⟩,
  ⟨2962308,3303736⟩,
  ⟨2962267,3303701⟩,
  ⟨2962226,3303666⟩,
  ⟨2962185,3303632⟩,
  ⟨2962144,3303597⟩,
  ⟨2962103,3303562⟩,
  ⟨2962061,3303528⟩,
  ⟨2962020,3303493⟩,
  ⟨2961979,3303458⟩,
  ⟨2961938,3303424⟩,
  ⟨2961897,3303389⟩,
  ⟨2961856,3303354⟩,
  ⟨2961814,3303320⟩,
  ⟨2961773,3303285⟩,
  ⟨2961732,3303250⟩,
  ⟨2961691,3303216⟩,
  ⟨2961650,3303181⟩,
  ⟨2961609,3303147⟩,
  ⟨2961567,3303112⟩,
  ⟨2961526,3303077⟩
]

theorem screenExample100000Block16160_16192 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16160 screenExample100000Boundary16192 screenExample100000Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16160 screenExample100000Rows16160_16192 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16192_16224 : List CellEndpoint := [
  ⟨2961485,3303043⟩,
  ⟨2961444,3303008⟩,
  ⟨2961403,3302973⟩,
  ⟨2961362,3302939⟩,
  ⟨2961321,3302904⟩,
  ⟨2961279,3302869⟩,
  ⟨2961238,3302835⟩,
  ⟨2961197,3302800⟩,
  ⟨2961156,3302766⟩,
  ⟨2961115,3302731⟩,
  ⟨2961074,3302696⟩,
  ⟨2961033,3302662⟩,
  ⟨2960991,3302627⟩,
  ⟨2960950,3302592⟩,
  ⟨2960909,3302558⟩,
  ⟨2960868,3302523⟩,
  ⟨2960827,3302489⟩,
  ⟨2960786,3302454⟩,
  ⟨2960745,3302419⟩,
  ⟨2960704,3302385⟩,
  ⟨2960662,3302350⟩,
  ⟨2960621,3302316⟩,
  ⟨2960580,3302281⟩,
  ⟨2960539,3302246⟩,
  ⟨2960498,3302212⟩,
  ⟨2960457,3302177⟩,
  ⟨2960416,3302143⟩,
  ⟨2960375,3302108⟩,
  ⟨2960333,3302074⟩,
  ⟨2960292,3302039⟩,
  ⟨2960251,3302004⟩,
  ⟨2960210,3301970⟩
]

theorem screenExample100000Block16192_16224 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16192 screenExample100000Boundary16224 screenExample100000Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16192 screenExample100000Rows16192_16224 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16224_16256 : List CellEndpoint := [
  ⟨2960169,3301935⟩,
  ⟨2960128,3301901⟩,
  ⟨2960087,3301866⟩,
  ⟨2960046,3301831⟩,
  ⟨2960005,3301797⟩,
  ⟨2959964,3301762⟩,
  ⟨2959922,3301728⟩,
  ⟨2959881,3301693⟩,
  ⟨2959840,3301659⟩,
  ⟨2959799,3301624⟩,
  ⟨2959758,3301589⟩,
  ⟨2959717,3301555⟩,
  ⟨2959676,3301520⟩,
  ⟨2959635,3301486⟩,
  ⟨2959594,3301451⟩,
  ⟨2959553,3301417⟩,
  ⟨2959512,3301382⟩,
  ⟨2959471,3301348⟩,
  ⟨2959430,3301313⟩,
  ⟨2959388,3301279⟩,
  ⟨2959347,3301244⟩,
  ⟨2959306,3301209⟩,
  ⟨2959265,3301175⟩,
  ⟨2959224,3301140⟩,
  ⟨2959183,3301106⟩,
  ⟨2959142,3301071⟩,
  ⟨2959101,3301037⟩,
  ⟨2959060,3301002⟩,
  ⟨2959019,3300968⟩,
  ⟨2958978,3300933⟩,
  ⟨2958937,3300899⟩,
  ⟨2958896,3300864⟩
]

theorem screenExample100000Block16224_16256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16224 screenExample100000Boundary16256 screenExample100000Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16224 screenExample100000Rows16224_16256 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16256_16288 : List CellEndpoint := [
  ⟨2958855,3300830⟩,
  ⟨2958814,3300795⟩,
  ⟨2958773,3300761⟩,
  ⟨2958732,3300726⟩,
  ⟨2958691,3300692⟩,
  ⟨2958650,3300657⟩,
  ⟨2958609,3300623⟩,
  ⟨2958568,3300588⟩,
  ⟨2958526,3300553⟩,
  ⟨2958485,3300519⟩,
  ⟨2958444,3300484⟩,
  ⟨2958403,3300450⟩,
  ⟨2958362,3300415⟩,
  ⟨2958321,3300381⟩,
  ⟨2958280,3300346⟩,
  ⟨2958239,3300312⟩,
  ⟨2958198,3300278⟩,
  ⟨2958157,3300243⟩,
  ⟨2958116,3300209⟩,
  ⟨2958075,3300174⟩,
  ⟨2958034,3300140⟩,
  ⟨2957993,3300105⟩,
  ⟨2957952,3300071⟩,
  ⟨2957911,3300036⟩,
  ⟨2957870,3300002⟩,
  ⟨2957829,3299967⟩,
  ⟨2957788,3299933⟩,
  ⟨2957747,3299898⟩,
  ⟨2957706,3299864⟩,
  ⟨2957665,3299829⟩,
  ⟨2957624,3299795⟩,
  ⟨2957583,3299760⟩
]

theorem screenExample100000Block16256_16288 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16256 screenExample100000Boundary16288 screenExample100000Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16256 screenExample100000Rows16256_16288 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16288_16320 : List CellEndpoint := [
  ⟨2957542,3299726⟩,
  ⟨2957501,3299691⟩,
  ⟨2957460,3299657⟩,
  ⟨2957419,3299623⟩,
  ⟨2957378,3299588⟩,
  ⟨2957337,3299554⟩,
  ⟨2957296,3299519⟩,
  ⟨2957255,3299485⟩,
  ⟨2957214,3299450⟩,
  ⟨2957173,3299416⟩,
  ⟨2957132,3299381⟩,
  ⟨2957091,3299347⟩,
  ⟨2957050,3299312⟩,
  ⟨2957010,3299278⟩,
  ⟨2956969,3299244⟩,
  ⟨2956928,3299209⟩,
  ⟨2956887,3299175⟩,
  ⟨2956846,3299140⟩,
  ⟨2956805,3299106⟩,
  ⟨2956764,3299071⟩,
  ⟨2956723,3299037⟩,
  ⟨2956682,3299003⟩,
  ⟨2956641,3298968⟩,
  ⟨2956600,3298934⟩,
  ⟨2956559,3298899⟩,
  ⟨2956518,3298865⟩,
  ⟨2956477,3298830⟩,
  ⟨2956436,3298796⟩,
  ⟨2956395,3298762⟩,
  ⟨2956354,3298727⟩,
  ⟨2956313,3298693⟩,
  ⟨2956272,3298658⟩
]

theorem screenExample100000Block16288_16320 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16288 screenExample100000Boundary16320 screenExample100000Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16288 screenExample100000Rows16288_16320 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16320_16352 : List CellEndpoint := [
  ⟨2956232,3298624⟩,
  ⟨2956191,3298590⟩,
  ⟨2956150,3298555⟩,
  ⟨2956109,3298521⟩,
  ⟨2956068,3298486⟩,
  ⟨2956027,3298452⟩,
  ⟨2955986,3298418⟩,
  ⟨2955945,3298383⟩,
  ⟨2955904,3298349⟩,
  ⟨2955863,3298314⟩,
  ⟨2955822,3298280⟩,
  ⟨2955781,3298246⟩,
  ⟨2955740,3298211⟩,
  ⟨2955700,3298177⟩,
  ⟨2955659,3298143⟩,
  ⟨2955618,3298108⟩,
  ⟨2955577,3298074⟩,
  ⟨2955536,3298039⟩,
  ⟨2955495,3298005⟩,
  ⟨2955454,3297971⟩,
  ⟨2955413,3297936⟩,
  ⟨2955372,3297902⟩,
  ⟨2955331,3297868⟩,
  ⟨2955291,3297833⟩,
  ⟨2955250,3297799⟩,
  ⟨2955209,3297764⟩,
  ⟨2955168,3297730⟩,
  ⟨2955127,3297696⟩,
  ⟨2955086,3297661⟩,
  ⟨2955045,3297627⟩,
  ⟨2955004,3297593⟩,
  ⟨2954963,3297558⟩
]

theorem screenExample100000Block16320_16352 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16320 screenExample100000Boundary16352 screenExample100000Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16320 screenExample100000Rows16320_16352 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16352_16384 : List CellEndpoint := [
  ⟨2954923,3297524⟩,
  ⟨2954882,3297490⟩,
  ⟨2954841,3297455⟩,
  ⟨2954800,3297421⟩,
  ⟨2954759,3297387⟩,
  ⟨2954718,3297352⟩,
  ⟨2954677,3297318⟩,
  ⟨2954636,3297284⟩,
  ⟨2954596,3297249⟩,
  ⟨2954555,3297215⟩,
  ⟨2954514,3297181⟩,
  ⟨2954473,3297146⟩,
  ⟨2954432,3297112⟩,
  ⟨2954391,3297078⟩,
  ⟨2954350,3297043⟩,
  ⟨2954309,3297009⟩,
  ⟨2954269,3296975⟩,
  ⟨2954228,3296940⟩,
  ⟨2954187,3296906⟩,
  ⟨2954146,3296872⟩,
  ⟨2954105,3296837⟩,
  ⟨2954064,3296803⟩,
  ⟨2954024,3296769⟩,
  ⟨2953983,3296734⟩,
  ⟨2953942,3296700⟩,
  ⟨2953901,3296666⟩,
  ⟨2953860,3296632⟩,
  ⟨2953819,3296597⟩,
  ⟨2953778,3296563⟩,
  ⟨2953738,3296529⟩,
  ⟨2953697,3296494⟩,
  ⟨2953656,3296460⟩
]

theorem screenExample100000Block16352_16384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16352 screenExample100000Boundary16384 screenExample100000Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 16352 screenExample100000Rows16352_16384 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows16128_16192 : List CellEndpoint := screenExample100000Rows16128_16160++screenExample100000Rows16160_16192
theorem screenExample100000Block16128_16192 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16128 screenExample100000Boundary16192 screenExample100000Rows16128_16192 :=
  screenExample100000Block16128_16160.append screenExample100000Block16160_16192

def screenExample100000Rows16192_16256 : List CellEndpoint := screenExample100000Rows16192_16224++screenExample100000Rows16224_16256
theorem screenExample100000Block16192_16256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16192 screenExample100000Boundary16256 screenExample100000Rows16192_16256 :=
  screenExample100000Block16192_16224.append screenExample100000Block16224_16256

def screenExample100000Rows16128_16256 : List CellEndpoint := screenExample100000Rows16128_16192++screenExample100000Rows16192_16256
theorem screenExample100000Block16128_16256 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16128 screenExample100000Boundary16256 screenExample100000Rows16128_16256 :=
  screenExample100000Block16128_16192.append screenExample100000Block16192_16256

def screenExample100000Rows16256_16320 : List CellEndpoint := screenExample100000Rows16256_16288++screenExample100000Rows16288_16320
theorem screenExample100000Block16256_16320 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16256 screenExample100000Boundary16320 screenExample100000Rows16256_16320 :=
  screenExample100000Block16256_16288.append screenExample100000Block16288_16320

def screenExample100000Rows16320_16384 : List CellEndpoint := screenExample100000Rows16320_16352++screenExample100000Rows16352_16384
theorem screenExample100000Block16320_16384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16320 screenExample100000Boundary16384 screenExample100000Rows16320_16384 :=
  screenExample100000Block16320_16352.append screenExample100000Block16352_16384

def screenExample100000Rows16256_16384 : List CellEndpoint := screenExample100000Rows16256_16320++screenExample100000Rows16320_16384
theorem screenExample100000Block16256_16384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16256 screenExample100000Boundary16384 screenExample100000Rows16256_16384 :=
  screenExample100000Block16256_16320.append screenExample100000Block16320_16384

def screenExample100000Rows16128_16384 : List CellEndpoint := screenExample100000Rows16128_16256++screenExample100000Rows16256_16384
theorem screenExample100000Block16128_16384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary16128 screenExample100000Boundary16384 screenExample100000Rows16128_16384 :=
  screenExample100000Block16128_16256.append screenExample100000Block16256_16384

end V8.RealModel.ScreenGrid
