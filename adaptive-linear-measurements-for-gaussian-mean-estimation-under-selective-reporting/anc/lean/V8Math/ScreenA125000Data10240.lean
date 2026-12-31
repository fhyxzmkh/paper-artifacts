import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows10240_10272 : List CellEndpoint := [
  ⟨3315068,3614328⟩,
  ⟨3315012,3614277⟩,
  ⟨3314956,3614227⟩,
  ⟨3314900,3614176⟩,
  ⟨3314844,3614126⟩,
  ⟨3314787,3614075⟩,
  ⟨3314731,3614024⟩,
  ⟨3314675,3613974⟩,
  ⟨3314619,3613923⟩,
  ⟨3314563,3613873⟩,
  ⟨3314507,3613822⟩,
  ⟨3314451,3613772⟩,
  ⟨3314395,3613721⟩,
  ⟨3314339,3613670⟩,
  ⟨3314283,3613620⟩,
  ⟨3314227,3613569⟩,
  ⟨3314171,3613519⟩,
  ⟨3314115,3613468⟩,
  ⟨3314059,3613418⟩,
  ⟨3314003,3613367⟩,
  ⟨3313947,3613317⟩,
  ⟨3313891,3613266⟩,
  ⟨3313835,3613216⟩,
  ⟨3313779,3613165⟩,
  ⟨3313723,3613115⟩,
  ⟨3313667,3613064⟩,
  ⟨3313611,3613014⟩,
  ⟨3313555,3612963⟩,
  ⟨3313499,3612913⟩,
  ⟨3313443,3612862⟩,
  ⟨3313387,3612812⟩,
  ⟨3313332,3612761⟩
]

theorem screenA125000Block10240_10272 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10240 screenA125000Boundary10272 screenA125000Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10240 screenA125000Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10272_10304 : List CellEndpoint := [
  ⟨3313276,3612711⟩,
  ⟨3313220,3612660⟩,
  ⟨3313164,3612610⟩,
  ⟨3313108,3612559⟩,
  ⟨3313052,3612509⟩,
  ⟨3312996,3612458⟩,
  ⟨3312940,3612408⟩,
  ⟨3312884,3612358⟩,
  ⟨3312828,3612307⟩,
  ⟨3312772,3612257⟩,
  ⟨3312716,3612206⟩,
  ⟨3312661,3612156⟩,
  ⟨3312605,3612105⟩,
  ⟨3312549,3612055⟩,
  ⟨3312493,3612005⟩,
  ⟨3312437,3611954⟩,
  ⟨3312381,3611904⟩,
  ⟨3312325,3611853⟩,
  ⟨3312269,3611803⟩,
  ⟨3312214,3611753⟩,
  ⟨3312158,3611702⟩,
  ⟨3312102,3611652⟩,
  ⟨3312046,3611601⟩,
  ⟨3311990,3611551⟩,
  ⟨3311934,3611501⟩,
  ⟨3311879,3611450⟩,
  ⟨3311823,3611400⟩,
  ⟨3311767,3611350⟩,
  ⟨3311711,3611299⟩,
  ⟨3311655,3611249⟩,
  ⟨3311599,3611199⟩,
  ⟨3311544,3611148⟩
]

theorem screenA125000Block10272_10304 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10272 screenA125000Boundary10304 screenA125000Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10272 screenA125000Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10304_10336 : List CellEndpoint := [
  ⟨3311488,3611098⟩,
  ⟨3311432,3611048⟩,
  ⟨3311376,3610997⟩,
  ⟨3311321,3610947⟩,
  ⟨3311265,3610897⟩,
  ⟨3311209,3610846⟩,
  ⟨3311153,3610796⟩,
  ⟨3311097,3610746⟩,
  ⟨3311042,3610695⟩,
  ⟨3310986,3610645⟩,
  ⟨3310930,3610595⟩,
  ⟨3310874,3610545⟩,
  ⟨3310819,3610494⟩,
  ⟨3310763,3610444⟩,
  ⟨3310707,3610394⟩,
  ⟨3310651,3610343⟩,
  ⟨3310596,3610293⟩,
  ⟨3310540,3610243⟩,
  ⟨3310484,3610193⟩,
  ⟨3310429,3610142⟩,
  ⟨3310373,3610092⟩,
  ⟨3310317,3610042⟩,
  ⟨3310261,3609992⟩,
  ⟨3310206,3609941⟩,
  ⟨3310150,3609891⟩,
  ⟨3310094,3609841⟩,
  ⟨3310039,3609791⟩,
  ⟨3309983,3609741⟩,
  ⟨3309927,3609690⟩,
  ⟨3309871,3609640⟩,
  ⟨3309816,3609590⟩,
  ⟨3309760,3609540⟩
]

theorem screenA125000Block10304_10336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10304 screenA125000Boundary10336 screenA125000Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10304 screenA125000Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10336_10368 : List CellEndpoint := [
  ⟨3309704,3609489⟩,
  ⟨3309649,3609439⟩,
  ⟨3309593,3609389⟩,
  ⟨3309537,3609339⟩,
  ⟨3309482,3609289⟩,
  ⟨3309426,3609239⟩,
  ⟨3309371,3609188⟩,
  ⟨3309315,3609138⟩,
  ⟨3309259,3609088⟩,
  ⟨3309204,3609038⟩,
  ⟨3309148,3608988⟩,
  ⟨3309092,3608938⟩,
  ⟨3309037,3608887⟩,
  ⟨3308981,3608837⟩,
  ⟨3308925,3608787⟩,
  ⟨3308870,3608737⟩,
  ⟨3308814,3608687⟩,
  ⟨3308759,3608637⟩,
  ⟨3308703,3608587⟩,
  ⟨3308647,3608536⟩,
  ⟨3308592,3608486⟩,
  ⟨3308536,3608436⟩,
  ⟨3308481,3608386⟩,
  ⟨3308425,3608336⟩,
  ⟨3308369,3608286⟩,
  ⟨3308314,3608236⟩,
  ⟨3308258,3608186⟩,
  ⟨3308203,3608136⟩,
  ⟨3308147,3608086⟩,
  ⟨3308092,3608036⟩,
  ⟨3308036,3607985⟩,
  ⟨3307981,3607935⟩
]

theorem screenA125000Block10336_10368 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10336 screenA125000Boundary10368 screenA125000Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10336 screenA125000Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10368_10400 : List CellEndpoint := [
  ⟨3307925,3607885⟩,
  ⟨3307869,3607835⟩,
  ⟨3307814,3607785⟩,
  ⟨3307758,3607735⟩,
  ⟨3307703,3607685⟩,
  ⟨3307647,3607635⟩,
  ⟨3307592,3607585⟩,
  ⟨3307536,3607535⟩,
  ⟨3307481,3607485⟩,
  ⟨3307425,3607435⟩,
  ⟨3307370,3607385⟩,
  ⟨3307314,3607335⟩,
  ⟨3307259,3607285⟩,
  ⟨3307203,3607235⟩,
  ⟨3307148,3607185⟩,
  ⟨3307092,3607135⟩,
  ⟨3307037,3607085⟩,
  ⟨3306981,3607035⟩,
  ⟨3306926,3606985⟩,
  ⟨3306871,3606935⟩,
  ⟨3306815,3606885⟩,
  ⟨3306760,3606835⟩,
  ⟨3306704,3606785⟩,
  ⟨3306649,3606735⟩,
  ⟨3306593,3606685⟩,
  ⟨3306538,3606635⟩,
  ⟨3306482,3606585⟩,
  ⟨3306427,3606535⟩,
  ⟨3306372,3606485⟩,
  ⟨3306316,3606435⟩,
  ⟨3306261,3606385⟩,
  ⟨3306205,3606335⟩
]

theorem screenA125000Block10368_10400 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10368 screenA125000Boundary10400 screenA125000Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10368 screenA125000Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10400_10432 : List CellEndpoint := [
  ⟨3306150,3606286⟩,
  ⟨3306095,3606236⟩,
  ⟨3306039,3606186⟩,
  ⟨3305984,3606136⟩,
  ⟨3305928,3606086⟩,
  ⟨3305873,3606036⟩,
  ⟨3305818,3605986⟩,
  ⟨3305762,3605936⟩,
  ⟨3305707,3605886⟩,
  ⟨3305651,3605836⟩,
  ⟨3305596,3605786⟩,
  ⟨3305541,3605737⟩,
  ⟨3305485,3605687⟩,
  ⟨3305430,3605637⟩,
  ⟨3305375,3605587⟩,
  ⟨3305319,3605537⟩,
  ⟨3305264,3605487⟩,
  ⟨3305209,3605437⟩,
  ⟨3305153,3605387⟩,
  ⟨3305098,3605338⟩,
  ⟨3305043,3605288⟩,
  ⟨3304987,3605238⟩,
  ⟨3304932,3605188⟩,
  ⟨3304877,3605138⟩,
  ⟨3304821,3605088⟩,
  ⟨3304766,3605039⟩,
  ⟨3304711,3604989⟩,
  ⟨3304656,3604939⟩,
  ⟨3304600,3604889⟩,
  ⟨3304545,3604839⟩,
  ⟨3304490,3604790⟩,
  ⟨3304434,3604740⟩
]

theorem screenA125000Block10400_10432 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10400 screenA125000Boundary10432 screenA125000Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10400 screenA125000Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10432_10464 : List CellEndpoint := [
  ⟨3304379,3604690⟩,
  ⟨3304324,3604640⟩,
  ⟨3304269,3604590⟩,
  ⟨3304213,3604541⟩,
  ⟨3304158,3604491⟩,
  ⟨3304103,3604441⟩,
  ⟨3304048,3604391⟩,
  ⟨3303992,3604342⟩,
  ⟨3303937,3604292⟩,
  ⟨3303882,3604242⟩,
  ⟨3303827,3604192⟩,
  ⟨3303771,3604143⟩,
  ⟨3303716,3604093⟩,
  ⟨3303661,3604043⟩,
  ⟨3303606,3603993⟩,
  ⟨3303551,3603944⟩,
  ⟨3303495,3603894⟩,
  ⟨3303440,3603844⟩,
  ⟨3303385,3603794⟩,
  ⟨3303330,3603745⟩,
  ⟨3303275,3603695⟩,
  ⟨3303219,3603645⟩,
  ⟨3303164,3603596⟩,
  ⟨3303109,3603546⟩,
  ⟨3303054,3603496⟩,
  ⟨3302999,3603446⟩,
  ⟨3302943,3603397⟩,
  ⟨3302888,3603347⟩,
  ⟨3302833,3603297⟩,
  ⟨3302778,3603248⟩,
  ⟨3302723,3603198⟩,
  ⟨3302668,3603148⟩
]

theorem screenA125000Block10432_10464 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10432 screenA125000Boundary10464 screenA125000Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10432 screenA125000Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10464_10496 : List CellEndpoint := [
  ⟨3302612,3603099⟩,
  ⟨3302557,3603049⟩,
  ⟨3302502,3602999⟩,
  ⟨3302447,3602950⟩,
  ⟨3302392,3602900⟩,
  ⟨3302337,3602850⟩,
  ⟨3302282,3602801⟩,
  ⟨3302227,3602751⟩,
  ⟨3302171,3602702⟩,
  ⟨3302116,3602652⟩,
  ⟨3302061,3602602⟩,
  ⟨3302006,3602553⟩,
  ⟨3301951,3602503⟩,
  ⟨3301896,3602453⟩,
  ⟨3301841,3602404⟩,
  ⟨3301786,3602354⟩,
  ⟨3301731,3602305⟩,
  ⟨3301676,3602255⟩,
  ⟨3301620,3602205⟩,
  ⟨3301565,3602156⟩,
  ⟨3301510,3602106⟩,
  ⟨3301455,3602057⟩,
  ⟨3301400,3602007⟩,
  ⟨3301345,3601958⟩,
  ⟨3301290,3601908⟩,
  ⟨3301235,3601858⟩,
  ⟨3301180,3601809⟩,
  ⟨3301125,3601759⟩,
  ⟨3301070,3601710⟩,
  ⟨3301015,3601660⟩,
  ⟨3300960,3601611⟩,
  ⟨3300905,3601561⟩
]

theorem screenA125000Block10464_10496 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10464 screenA125000Boundary10496 screenA125000Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10464 screenA125000Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10496_10528 : List CellEndpoint := [
  ⟨3300850,3601512⟩,
  ⟨3300795,3601462⟩,
  ⟨3300740,3601413⟩,
  ⟨3300685,3601363⟩,
  ⟨3300630,3601314⟩,
  ⟨3300575,3601264⟩,
  ⟨3300520,3601215⟩,
  ⟨3300465,3601165⟩,
  ⟨3300410,3601116⟩,
  ⟨3300355,3601066⟩,
  ⟨3300300,3601017⟩,
  ⟨3300245,3600967⟩,
  ⟨3300190,3600918⟩,
  ⟨3300135,3600868⟩,
  ⟨3300080,3600819⟩,
  ⟨3300025,3600769⟩,
  ⟨3299970,3600720⟩,
  ⟨3299915,3600670⟩,
  ⟨3299860,3600621⟩,
  ⟨3299805,3600571⟩,
  ⟨3299750,3600522⟩,
  ⟨3299695,3600472⟩,
  ⟨3299640,3600423⟩,
  ⟨3299585,3600374⟩,
  ⟨3299531,3600324⟩,
  ⟨3299476,3600275⟩,
  ⟨3299421,3600225⟩,
  ⟨3299366,3600176⟩,
  ⟨3299311,3600126⟩,
  ⟨3299256,3600077⟩,
  ⟨3299201,3600028⟩,
  ⟨3299146,3599978⟩
]

theorem screenA125000Block10496_10528 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10496 screenA125000Boundary10528 screenA125000Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10496 screenA125000Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10528_10560 : List CellEndpoint := [
  ⟨3299091,3599929⟩,
  ⟨3299036,3599879⟩,
  ⟨3298982,3599830⟩,
  ⟨3298927,3599781⟩,
  ⟨3298872,3599731⟩,
  ⟨3298817,3599682⟩,
  ⟨3298762,3599633⟩,
  ⟨3298707,3599583⟩,
  ⟨3298652,3599534⟩,
  ⟨3298598,3599484⟩,
  ⟨3298543,3599435⟩,
  ⟨3298488,3599386⟩,
  ⟨3298433,3599336⟩,
  ⟨3298378,3599287⟩,
  ⟨3298323,3599238⟩,
  ⟨3298269,3599188⟩,
  ⟨3298214,3599139⟩,
  ⟨3298159,3599090⟩,
  ⟨3298104,3599040⟩,
  ⟨3298049,3598991⟩,
  ⟨3297994,3598942⟩,
  ⟨3297940,3598892⟩,
  ⟨3297885,3598843⟩,
  ⟨3297830,3598794⟩,
  ⟨3297775,3598745⟩,
  ⟨3297721,3598695⟩,
  ⟨3297666,3598646⟩,
  ⟨3297611,3598597⟩,
  ⟨3297556,3598547⟩,
  ⟨3297501,3598498⟩,
  ⟨3297447,3598449⟩,
  ⟨3297392,3598400⟩
]

theorem screenA125000Block10528_10560 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10528 screenA125000Boundary10560 screenA125000Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10528 screenA125000Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10560_10592 : List CellEndpoint := [
  ⟨3297337,3598350⟩,
  ⟨3297282,3598301⟩,
  ⟨3297228,3598252⟩,
  ⟨3297173,3598202⟩,
  ⟨3297118,3598153⟩,
  ⟨3297063,3598104⟩,
  ⟨3297009,3598055⟩,
  ⟨3296954,3598005⟩,
  ⟨3296899,3597956⟩,
  ⟨3296844,3597907⟩,
  ⟨3296790,3597858⟩,
  ⟨3296735,3597809⟩,
  ⟨3296680,3597759⟩,
  ⟨3296626,3597710⟩,
  ⟨3296571,3597661⟩,
  ⟨3296516,3597612⟩,
  ⟨3296461,3597562⟩,
  ⟨3296407,3597513⟩,
  ⟨3296352,3597464⟩,
  ⟨3296297,3597415⟩,
  ⟨3296243,3597366⟩,
  ⟨3296188,3597317⟩,
  ⟨3296133,3597267⟩,
  ⟨3296079,3597218⟩,
  ⟨3296024,3597169⟩,
  ⟨3295969,3597120⟩,
  ⟨3295915,3597071⟩,
  ⟨3295860,3597022⟩,
  ⟨3295805,3596972⟩,
  ⟨3295751,3596923⟩,
  ⟨3295696,3596874⟩,
  ⟨3295641,3596825⟩
]

theorem screenA125000Block10560_10592 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10560 screenA125000Boundary10592 screenA125000Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10560 screenA125000Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10592_10624 : List CellEndpoint := [
  ⟨3295587,3596776⟩,
  ⟨3295532,3596727⟩,
  ⟨3295478,3596678⟩,
  ⟨3295423,3596628⟩,
  ⟨3295368,3596579⟩,
  ⟨3295314,3596530⟩,
  ⟨3295259,3596481⟩,
  ⟨3295204,3596432⟩,
  ⟨3295150,3596383⟩,
  ⟨3295095,3596334⟩,
  ⟨3295041,3596285⟩,
  ⟨3294986,3596236⟩,
  ⟨3294931,3596186⟩,
  ⟨3294877,3596137⟩,
  ⟨3294822,3596088⟩,
  ⟨3294768,3596039⟩,
  ⟨3294713,3595990⟩,
  ⟨3294659,3595941⟩,
  ⟨3294604,3595892⟩,
  ⟨3294549,3595843⟩,
  ⟨3294495,3595794⟩,
  ⟨3294440,3595745⟩,
  ⟨3294386,3595696⟩,
  ⟨3294331,3595647⟩,
  ⟨3294277,3595598⟩,
  ⟨3294222,3595549⟩,
  ⟨3294168,3595500⟩,
  ⟨3294113,3595451⟩,
  ⟨3294059,3595402⟩,
  ⟨3294004,3595353⟩,
  ⟨3293949,3595303⟩,
  ⟨3293895,3595254⟩
]

theorem screenA125000Block10592_10624 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10592 screenA125000Boundary10624 screenA125000Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10592 screenA125000Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10624_10656 : List CellEndpoint := [
  ⟨3293840,3595205⟩,
  ⟨3293786,3595156⟩,
  ⟨3293731,3595107⟩,
  ⟨3293677,3595058⟩,
  ⟨3293622,3595009⟩,
  ⟨3293568,3594960⟩,
  ⟨3293514,3594911⟩,
  ⟨3293459,3594863⟩,
  ⟨3293405,3594814⟩,
  ⟨3293350,3594765⟩,
  ⟨3293296,3594716⟩,
  ⟨3293241,3594667⟩,
  ⟨3293187,3594618⟩,
  ⟨3293132,3594569⟩,
  ⟨3293078,3594520⟩,
  ⟨3293023,3594471⟩,
  ⟨3292969,3594422⟩,
  ⟨3292914,3594373⟩,
  ⟨3292860,3594324⟩,
  ⟨3292806,3594275⟩,
  ⟨3292751,3594226⟩,
  ⟨3292697,3594177⟩,
  ⟨3292642,3594128⟩,
  ⟨3292588,3594079⟩,
  ⟨3292534,3594030⟩,
  ⟨3292479,3593982⟩,
  ⟨3292425,3593933⟩,
  ⟨3292370,3593884⟩,
  ⟨3292316,3593835⟩,
  ⟨3292262,3593786⟩,
  ⟨3292207,3593737⟩,
  ⟨3292153,3593688⟩
]

theorem screenA125000Block10624_10656 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10624 screenA125000Boundary10656 screenA125000Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10624 screenA125000Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10656_10688 : List CellEndpoint := [
  ⟨3292098,3593639⟩,
  ⟨3292044,3593590⟩,
  ⟨3291990,3593542⟩,
  ⟨3291935,3593493⟩,
  ⟨3291881,3593444⟩,
  ⟨3291827,3593395⟩,
  ⟨3291772,3593346⟩,
  ⟨3291718,3593297⟩,
  ⟨3291663,3593248⟩,
  ⟨3291609,3593200⟩,
  ⟨3291555,3593151⟩,
  ⟨3291500,3593102⟩,
  ⟨3291446,3593053⟩,
  ⟨3291392,3593004⟩,
  ⟨3291337,3592955⟩,
  ⟨3291283,3592907⟩,
  ⟨3291229,3592858⟩,
  ⟨3291174,3592809⟩,
  ⟨3291120,3592760⟩,
  ⟨3291066,3592711⟩,
  ⟨3291012,3592662⟩,
  ⟨3290957,3592614⟩,
  ⟨3290903,3592565⟩,
  ⟨3290849,3592516⟩,
  ⟨3290794,3592467⟩,
  ⟨3290740,3592419⟩,
  ⟨3290686,3592370⟩,
  ⟨3290632,3592321⟩,
  ⟨3290577,3592272⟩,
  ⟨3290523,3592223⟩,
  ⟨3290469,3592175⟩,
  ⟨3290414,3592126⟩
]

theorem screenA125000Block10656_10688 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10656 screenA125000Boundary10688 screenA125000Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10656 screenA125000Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10688_10720 : List CellEndpoint := [
  ⟨3290360,3592077⟩,
  ⟨3290306,3592028⟩,
  ⟨3290252,3591980⟩,
  ⟨3290197,3591931⟩,
  ⟨3290143,3591882⟩,
  ⟨3290089,3591833⟩,
  ⟨3290035,3591785⟩,
  ⟨3289980,3591736⟩,
  ⟨3289926,3591687⟩,
  ⟨3289872,3591639⟩,
  ⟨3289818,3591590⟩,
  ⟨3289764,3591541⟩,
  ⟨3289709,3591492⟩,
  ⟨3289655,3591444⟩,
  ⟨3289601,3591395⟩,
  ⟨3289547,3591346⟩,
  ⟨3289493,3591298⟩,
  ⟨3289438,3591249⟩,
  ⟨3289384,3591200⟩,
  ⟨3289330,3591152⟩,
  ⟨3289276,3591103⟩,
  ⟨3289222,3591054⟩,
  ⟨3289167,3591006⟩,
  ⟨3289113,3590957⟩,
  ⟨3289059,3590908⟩,
  ⟨3289005,3590860⟩,
  ⟨3288951,3590811⟩,
  ⟨3288897,3590762⟩,
  ⟨3288842,3590714⟩,
  ⟨3288788,3590665⟩,
  ⟨3288734,3590616⟩,
  ⟨3288680,3590568⟩
]

theorem screenA125000Block10688_10720 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10688 screenA125000Boundary10720 screenA125000Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10688 screenA125000Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10720_10752 : List CellEndpoint := [
  ⟨3288626,3590519⟩,
  ⟨3288572,3590471⟩,
  ⟨3288518,3590422⟩,
  ⟨3288463,3590373⟩,
  ⟨3288409,3590325⟩,
  ⟨3288355,3590276⟩,
  ⟨3288301,3590227⟩,
  ⟨3288247,3590179⟩,
  ⟨3288193,3590130⟩,
  ⟨3288139,3590082⟩,
  ⟨3288085,3590033⟩,
  ⟨3288031,3589985⟩,
  ⟨3287977,3589936⟩,
  ⟨3287922,3589887⟩,
  ⟨3287868,3589839⟩,
  ⟨3287814,3589790⟩,
  ⟨3287760,3589742⟩,
  ⟨3287706,3589693⟩,
  ⟨3287652,3589645⟩,
  ⟨3287598,3589596⟩,
  ⟨3287544,3589547⟩,
  ⟨3287490,3589499⟩,
  ⟨3287436,3589450⟩,
  ⟨3287382,3589402⟩,
  ⟨3287328,3589353⟩,
  ⟨3287274,3589305⟩,
  ⟨3287220,3589256⟩,
  ⟨3287166,3589208⟩,
  ⟨3287112,3589159⟩,
  ⟨3287058,3589111⟩,
  ⟨3287004,3589062⟩,
  ⟨3286950,3589014⟩
]

theorem screenA125000Block10720_10752 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10720 screenA125000Boundary10752 screenA125000Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10720 screenA125000Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10240_10304 : List CellEndpoint := screenA125000Rows10240_10272++screenA125000Rows10272_10304
theorem screenA125000Block10240_10304 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10240 screenA125000Boundary10304 screenA125000Rows10240_10304 :=
  screenA125000Block10240_10272.append screenA125000Block10272_10304

def screenA125000Rows10304_10368 : List CellEndpoint := screenA125000Rows10304_10336++screenA125000Rows10336_10368
theorem screenA125000Block10304_10368 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10304 screenA125000Boundary10368 screenA125000Rows10304_10368 :=
  screenA125000Block10304_10336.append screenA125000Block10336_10368

def screenA125000Rows10240_10368 : List CellEndpoint := screenA125000Rows10240_10304++screenA125000Rows10304_10368
theorem screenA125000Block10240_10368 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10240 screenA125000Boundary10368 screenA125000Rows10240_10368 :=
  screenA125000Block10240_10304.append screenA125000Block10304_10368

def screenA125000Rows10368_10432 : List CellEndpoint := screenA125000Rows10368_10400++screenA125000Rows10400_10432
theorem screenA125000Block10368_10432 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10368 screenA125000Boundary10432 screenA125000Rows10368_10432 :=
  screenA125000Block10368_10400.append screenA125000Block10400_10432

def screenA125000Rows10432_10496 : List CellEndpoint := screenA125000Rows10432_10464++screenA125000Rows10464_10496
theorem screenA125000Block10432_10496 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10432 screenA125000Boundary10496 screenA125000Rows10432_10496 :=
  screenA125000Block10432_10464.append screenA125000Block10464_10496

def screenA125000Rows10368_10496 : List CellEndpoint := screenA125000Rows10368_10432++screenA125000Rows10432_10496
theorem screenA125000Block10368_10496 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10368 screenA125000Boundary10496 screenA125000Rows10368_10496 :=
  screenA125000Block10368_10432.append screenA125000Block10432_10496

def screenA125000Rows10240_10496 : List CellEndpoint := screenA125000Rows10240_10368++screenA125000Rows10368_10496
theorem screenA125000Block10240_10496 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10240 screenA125000Boundary10496 screenA125000Rows10240_10496 :=
  screenA125000Block10240_10368.append screenA125000Block10368_10496

def screenA125000Rows10496_10560 : List CellEndpoint := screenA125000Rows10496_10528++screenA125000Rows10528_10560
theorem screenA125000Block10496_10560 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10496 screenA125000Boundary10560 screenA125000Rows10496_10560 :=
  screenA125000Block10496_10528.append screenA125000Block10528_10560

def screenA125000Rows10560_10624 : List CellEndpoint := screenA125000Rows10560_10592++screenA125000Rows10592_10624
theorem screenA125000Block10560_10624 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10560 screenA125000Boundary10624 screenA125000Rows10560_10624 :=
  screenA125000Block10560_10592.append screenA125000Block10592_10624

def screenA125000Rows10496_10624 : List CellEndpoint := screenA125000Rows10496_10560++screenA125000Rows10560_10624
theorem screenA125000Block10496_10624 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10496 screenA125000Boundary10624 screenA125000Rows10496_10624 :=
  screenA125000Block10496_10560.append screenA125000Block10560_10624

def screenA125000Rows10624_10688 : List CellEndpoint := screenA125000Rows10624_10656++screenA125000Rows10656_10688
theorem screenA125000Block10624_10688 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10624 screenA125000Boundary10688 screenA125000Rows10624_10688 :=
  screenA125000Block10624_10656.append screenA125000Block10656_10688

def screenA125000Rows10688_10752 : List CellEndpoint := screenA125000Rows10688_10720++screenA125000Rows10720_10752
theorem screenA125000Block10688_10752 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10688 screenA125000Boundary10752 screenA125000Rows10688_10752 :=
  screenA125000Block10688_10720.append screenA125000Block10720_10752

def screenA125000Rows10624_10752 : List CellEndpoint := screenA125000Rows10624_10688++screenA125000Rows10688_10752
theorem screenA125000Block10624_10752 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10624 screenA125000Boundary10752 screenA125000Rows10624_10752 :=
  screenA125000Block10624_10688.append screenA125000Block10688_10752

def screenA125000Rows10496_10752 : List CellEndpoint := screenA125000Rows10496_10624++screenA125000Rows10624_10752
theorem screenA125000Block10496_10752 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10496 screenA125000Boundary10752 screenA125000Rows10496_10752 :=
  screenA125000Block10496_10624.append screenA125000Block10624_10752

def screenA125000Rows10240_10752 : List CellEndpoint := screenA125000Rows10240_10496++screenA125000Rows10496_10752
theorem screenA125000Block10240_10752 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10240 screenA125000Boundary10752 screenA125000Rows10240_10752 :=
  screenA125000Block10240_10496.append screenA125000Block10496_10752

end V8.RealModel.ScreenGrid
