import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows15872_15904 : List CellEndpoint := [
  ⟨3287975,3595448⟩,
  ⟨3287938,3595415⟩,
  ⟨3287900,3595382⟩,
  ⟨3287863,3595349⟩,
  ⟨3287825,3595317⟩,
  ⟨3287788,3595284⟩,
  ⟨3287751,3595251⟩,
  ⟨3287713,3595218⟩,
  ⟨3287676,3595185⟩,
  ⟨3287638,3595153⟩,
  ⟨3287601,3595120⟩,
  ⟨3287563,3595087⟩,
  ⟨3287526,3595054⟩,
  ⟨3287489,3595022⟩,
  ⟨3287451,3594989⟩,
  ⟨3287414,3594956⟩,
  ⟨3287376,3594923⟩,
  ⟨3287339,3594890⟩,
  ⟨3287301,3594858⟩,
  ⟨3287264,3594825⟩,
  ⟨3287227,3594792⟩,
  ⟨3287189,3594759⟩,
  ⟨3287152,3594727⟩,
  ⟨3287114,3594694⟩,
  ⟨3287077,3594661⟩,
  ⟨3287040,3594628⟩,
  ⟨3287002,3594596⟩,
  ⟨3286965,3594563⟩,
  ⟨3286927,3594530⟩,
  ⟨3286890,3594497⟩,
  ⟨3286853,3594465⟩,
  ⟨3286815,3594432⟩
]

theorem screenA268900Block15872_15904 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15872 screenA268900Boundary15904 screenA268900Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15872 screenA268900Rows15872_15904 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15904_15936 : List CellEndpoint := [
  ⟨3286778,3594399⟩,
  ⟨3286740,3594366⟩,
  ⟨3286703,3594334⟩,
  ⟨3286666,3594301⟩,
  ⟨3286628,3594268⟩,
  ⟨3286591,3594235⟩,
  ⟨3286553,3594203⟩,
  ⟨3286516,3594170⟩,
  ⟨3286479,3594137⟩,
  ⟨3286441,3594104⟩,
  ⟨3286404,3594072⟩,
  ⟨3286366,3594039⟩,
  ⟨3286329,3594006⟩,
  ⟨3286292,3593974⟩,
  ⟨3286254,3593941⟩,
  ⟨3286217,3593908⟩,
  ⟨3286180,3593875⟩,
  ⟨3286142,3593843⟩,
  ⟨3286105,3593810⟩,
  ⟨3286068,3593777⟩,
  ⟨3286030,3593745⟩,
  ⟨3285993,3593712⟩,
  ⟨3285955,3593679⟩,
  ⟨3285918,3593646⟩,
  ⟨3285881,3593614⟩,
  ⟨3285843,3593581⟩,
  ⟨3285806,3593548⟩,
  ⟨3285769,3593516⟩,
  ⟨3285731,3593483⟩,
  ⟨3285694,3593450⟩,
  ⟨3285657,3593418⟩,
  ⟨3285619,3593385⟩
]

theorem screenA268900Block15904_15936 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15904 screenA268900Boundary15936 screenA268900Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15904 screenA268900Rows15904_15936 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15936_15968 : List CellEndpoint := [
  ⟨3285582,3593352⟩,
  ⟨3285545,3593319⟩,
  ⟨3285507,3593287⟩,
  ⟨3285470,3593254⟩,
  ⟨3285433,3593221⟩,
  ⟨3285395,3593189⟩,
  ⟨3285358,3593156⟩,
  ⟨3285321,3593123⟩,
  ⟨3285283,3593091⟩,
  ⟨3285246,3593058⟩,
  ⟨3285209,3593025⟩,
  ⟨3285171,3592993⟩,
  ⟨3285134,3592960⟩,
  ⟨3285097,3592927⟩,
  ⟨3285059,3592895⟩,
  ⟨3285022,3592862⟩,
  ⟨3284985,3592829⟩,
  ⟨3284948,3592797⟩,
  ⟨3284910,3592764⟩,
  ⟨3284873,3592731⟩,
  ⟨3284836,3592699⟩,
  ⟨3284798,3592666⟩,
  ⟨3284761,3592633⟩,
  ⟨3284724,3592601⟩,
  ⟨3284686,3592568⟩,
  ⟨3284649,3592536⟩,
  ⟨3284612,3592503⟩,
  ⟨3284575,3592470⟩,
  ⟨3284537,3592438⟩,
  ⟨3284500,3592405⟩,
  ⟨3284463,3592372⟩,
  ⟨3284425,3592340⟩
]

theorem screenA268900Block15936_15968 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15936 screenA268900Boundary15968 screenA268900Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15936 screenA268900Rows15936_15968 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15968_16000 : List CellEndpoint := [
  ⟨3284388,3592307⟩,
  ⟨3284351,3592274⟩,
  ⟨3284314,3592242⟩,
  ⟨3284276,3592209⟩,
  ⟨3284239,3592177⟩,
  ⟨3284202,3592144⟩,
  ⟨3284165,3592111⟩,
  ⟨3284127,3592079⟩,
  ⟨3284090,3592046⟩,
  ⟨3284053,3592013⟩,
  ⟨3284015,3591981⟩,
  ⟨3283978,3591948⟩,
  ⟨3283941,3591916⟩,
  ⟨3283904,3591883⟩,
  ⟨3283866,3591850⟩,
  ⟨3283829,3591818⟩,
  ⟨3283792,3591785⟩,
  ⟨3283755,3591753⟩,
  ⟨3283717,3591720⟩,
  ⟨3283680,3591687⟩,
  ⟨3283643,3591655⟩,
  ⟨3283606,3591622⟩,
  ⟨3283568,3591590⟩,
  ⟨3283531,3591557⟩,
  ⟨3283494,3591524⟩,
  ⟨3283457,3591492⟩,
  ⟨3283419,3591459⟩,
  ⟨3283382,3591427⟩,
  ⟨3283345,3591394⟩,
  ⟨3283308,3591362⟩,
  ⟨3283271,3591329⟩,
  ⟨3283233,3591296⟩
]

theorem screenA268900Block15968_16000 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15968 screenA268900Boundary16000 screenA268900Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 15968 screenA268900Rows15968_16000 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16000_16032 : List CellEndpoint := [
  ⟨3283196,3591264⟩,
  ⟨3283159,3591231⟩,
  ⟨3283122,3591199⟩,
  ⟨3283084,3591166⟩,
  ⟨3283047,3591134⟩,
  ⟨3283010,3591101⟩,
  ⟨3282973,3591068⟩,
  ⟨3282936,3591036⟩,
  ⟨3282898,3591003⟩,
  ⟨3282861,3590971⟩,
  ⟨3282824,3590938⟩,
  ⟨3282787,3590906⟩,
  ⟨3282749,3590873⟩,
  ⟨3282712,3590841⟩,
  ⟨3282675,3590808⟩,
  ⟨3282638,3590775⟩,
  ⟨3282601,3590743⟩,
  ⟨3282563,3590710⟩,
  ⟨3282526,3590678⟩,
  ⟨3282489,3590645⟩,
  ⟨3282452,3590613⟩,
  ⟨3282415,3590580⟩,
  ⟨3282378,3590548⟩,
  ⟨3282340,3590515⟩,
  ⟨3282303,3590483⟩,
  ⟨3282266,3590450⟩,
  ⟨3282229,3590418⟩,
  ⟨3282192,3590385⟩,
  ⟨3282154,3590353⟩,
  ⟨3282117,3590320⟩,
  ⟨3282080,3590287⟩,
  ⟨3282043,3590255⟩
]

theorem screenA268900Block16000_16032 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16000 screenA268900Boundary16032 screenA268900Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16000 screenA268900Rows16000_16032 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16032_16064 : List CellEndpoint := [
  ⟨3282006,3590222⟩,
  ⟨3281969,3590190⟩,
  ⟨3281931,3590157⟩,
  ⟨3281894,3590125⟩,
  ⟨3281857,3590092⟩,
  ⟨3281820,3590060⟩,
  ⟨3281783,3590027⟩,
  ⟨3281746,3589995⟩,
  ⟨3281708,3589962⟩,
  ⟨3281671,3589930⟩,
  ⟨3281634,3589897⟩,
  ⟨3281597,3589865⟩,
  ⟨3281560,3589832⟩,
  ⟨3281523,3589800⟩,
  ⟨3281486,3589767⟩,
  ⟨3281448,3589735⟩,
  ⟨3281411,3589702⟩,
  ⟨3281374,3589670⟩,
  ⟨3281337,3589637⟩,
  ⟨3281300,3589605⟩,
  ⟨3281263,3589572⟩,
  ⟨3281226,3589540⟩,
  ⟨3281188,3589508⟩,
  ⟨3281151,3589475⟩,
  ⟨3281114,3589443⟩,
  ⟨3281077,3589410⟩,
  ⟨3281040,3589378⟩,
  ⟨3281003,3589345⟩,
  ⟨3280966,3589313⟩,
  ⟨3280929,3589280⟩,
  ⟨3280891,3589248⟩,
  ⟨3280854,3589215⟩
]

theorem screenA268900Block16032_16064 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16032 screenA268900Boundary16064 screenA268900Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16032 screenA268900Rows16032_16064 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16064_16096 : List CellEndpoint := [
  ⟨3280817,3589183⟩,
  ⟨3280780,3589150⟩,
  ⟨3280743,3589118⟩,
  ⟨3280706,3589085⟩,
  ⟨3280669,3589053⟩,
  ⟨3280632,3589021⟩,
  ⟨3280595,3588988⟩,
  ⟨3280557,3588956⟩,
  ⟨3280520,3588923⟩,
  ⟨3280483,3588891⟩,
  ⟨3280446,3588858⟩,
  ⟨3280409,3588826⟩,
  ⟨3280372,3588793⟩,
  ⟨3280335,3588761⟩,
  ⟨3280298,3588729⟩,
  ⟨3280261,3588696⟩,
  ⟨3280224,3588664⟩,
  ⟨3280186,3588631⟩,
  ⟨3280149,3588599⟩,
  ⟨3280112,3588566⟩,
  ⟨3280075,3588534⟩,
  ⟨3280038,3588502⟩,
  ⟨3280001,3588469⟩,
  ⟨3279964,3588437⟩,
  ⟨3279927,3588404⟩,
  ⟨3279890,3588372⟩,
  ⟨3279853,3588339⟩,
  ⟨3279816,3588307⟩,
  ⟨3279779,3588275⟩,
  ⟨3279742,3588242⟩,
  ⟨3279704,3588210⟩,
  ⟨3279667,3588177⟩
]

theorem screenA268900Block16064_16096 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16064 screenA268900Boundary16096 screenA268900Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16064 screenA268900Rows16064_16096 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows16096_16128 : List CellEndpoint := [
  ⟨3279630,3588145⟩,
  ⟨3279593,3588113⟩,
  ⟨3279556,3588080⟩,
  ⟨3279519,3588048⟩,
  ⟨3279482,3588015⟩,
  ⟨3279445,3587983⟩,
  ⟨3279408,3587951⟩,
  ⟨3279371,3587918⟩,
  ⟨3279334,3587886⟩,
  ⟨3279297,3587853⟩,
  ⟨3279260,3587821⟩,
  ⟨3279223,3587789⟩,
  ⟨3279186,3587756⟩,
  ⟨3279149,3587724⟩,
  ⟨3279112,3587692⟩,
  ⟨3279075,3587659⟩,
  ⟨3279038,3587627⟩,
  ⟨3279001,3587594⟩,
  ⟨3278964,3587562⟩,
  ⟨3278927,3587530⟩,
  ⟨3278889,3587497⟩,
  ⟨3278852,3587465⟩,
  ⟨3278815,3587433⟩,
  ⟨3278778,3587400⟩,
  ⟨3278741,3587368⟩,
  ⟨3278704,3587335⟩,
  ⟨3278667,3587303⟩,
  ⟨3278630,3587271⟩,
  ⟨3278593,3587238⟩,
  ⟨3278556,3587206⟩,
  ⟨3278519,3587174⟩,
  ⟨3278482,3587141⟩
]

theorem screenA268900Block16096_16128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16096 screenA268900Boundary16128 screenA268900Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 16096 screenA268900Rows16096_16128 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows15872_15936 : List CellEndpoint := screenA268900Rows15872_15904++screenA268900Rows15904_15936
theorem screenA268900Block15872_15936 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15872 screenA268900Boundary15936 screenA268900Rows15872_15936 :=
  screenA268900Block15872_15904.append screenA268900Block15904_15936

def screenA268900Rows15936_16000 : List CellEndpoint := screenA268900Rows15936_15968++screenA268900Rows15968_16000
theorem screenA268900Block15936_16000 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15936 screenA268900Boundary16000 screenA268900Rows15936_16000 :=
  screenA268900Block15936_15968.append screenA268900Block15968_16000

def screenA268900Rows15872_16000 : List CellEndpoint := screenA268900Rows15872_15936++screenA268900Rows15936_16000
theorem screenA268900Block15872_16000 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15872 screenA268900Boundary16000 screenA268900Rows15872_16000 :=
  screenA268900Block15872_15936.append screenA268900Block15936_16000

def screenA268900Rows16000_16064 : List CellEndpoint := screenA268900Rows16000_16032++screenA268900Rows16032_16064
theorem screenA268900Block16000_16064 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16000 screenA268900Boundary16064 screenA268900Rows16000_16064 :=
  screenA268900Block16000_16032.append screenA268900Block16032_16064

def screenA268900Rows16064_16128 : List CellEndpoint := screenA268900Rows16064_16096++screenA268900Rows16096_16128
theorem screenA268900Block16064_16128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16064 screenA268900Boundary16128 screenA268900Rows16064_16128 :=
  screenA268900Block16064_16096.append screenA268900Block16096_16128

def screenA268900Rows16000_16128 : List CellEndpoint := screenA268900Rows16000_16064++screenA268900Rows16064_16128
theorem screenA268900Block16000_16128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary16000 screenA268900Boundary16128 screenA268900Rows16000_16128 :=
  screenA268900Block16000_16064.append screenA268900Block16064_16128

def screenA268900Rows15872_16128 : List CellEndpoint := screenA268900Rows15872_16000++screenA268900Rows16000_16128
theorem screenA268900Block15872_16128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary15872 screenA268900Boundary16128 screenA268900Rows15872_16128 :=
  screenA268900Block15872_16000.append screenA268900Block16000_16128

end V8.RealModel.ScreenGrid
