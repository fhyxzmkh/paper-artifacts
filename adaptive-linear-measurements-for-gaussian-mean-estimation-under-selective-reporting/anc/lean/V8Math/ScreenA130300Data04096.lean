import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows04096_04128 : List CellEndpoint := [
  ⟨3810439,4073993⟩,
  ⟨3810319,4073880⟩,
  ⟨3810198,4073766⟩,
  ⟨3810077,4073652⟩,
  ⟨3809957,4073539⟩,
  ⟨3809836,4073425⟩,
  ⟨3809716,4073312⟩,
  ⟨3809595,4073198⟩,
  ⟨3809475,4073085⟩,
  ⟨3809354,4072971⟩,
  ⟨3809234,4072858⟩,
  ⟨3809113,4072744⟩,
  ⟨3808993,4072631⟩,
  ⟨3808872,4072518⟩,
  ⟨3808752,4072404⟩,
  ⟨3808632,4072291⟩,
  ⟨3808511,4072178⟩,
  ⟨3808391,4072065⟩,
  ⟨3808271,4071951⟩,
  ⟨3808151,4071838⟩,
  ⟨3808031,4071725⟩,
  ⟨3807910,4071612⟩,
  ⟨3807790,4071499⟩,
  ⟨3807670,4071386⟩,
  ⟨3807550,4071273⟩,
  ⟨3807430,4071160⟩,
  ⟨3807310,4071047⟩,
  ⟨3807190,4070934⟩,
  ⟨3807070,4070821⟩,
  ⟨3806950,4070708⟩,
  ⟨3806830,4070595⟩,
  ⟨3806710,4070482⟩
]

theorem screenA130300Block04096_04128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04096 screenA130300Boundary04128 screenA130300Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4096 screenA130300Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04128_04160 : List CellEndpoint := [
  ⟨3806590,4070369⟩,
  ⟨3806470,4070256⟩,
  ⟨3806350,4070143⟩,
  ⟨3806231,4070030⟩,
  ⟨3806111,4069918⟩,
  ⟨3805991,4069805⟩,
  ⟨3805871,4069692⟩,
  ⟨3805752,4069579⟩,
  ⟨3805632,4069467⟩,
  ⟨3805512,4069354⟩,
  ⟨3805393,4069241⟩,
  ⟨3805273,4069129⟩,
  ⟨3805153,4069016⟩,
  ⟨3805034,4068904⟩,
  ⟨3804914,4068791⟩,
  ⟨3804795,4068679⟩,
  ⟨3804675,4068566⟩,
  ⟨3804556,4068454⟩,
  ⟨3804436,4068341⟩,
  ⟨3804317,4068229⟩,
  ⟨3804198,4068116⟩,
  ⟨3804078,4068004⟩,
  ⟨3803959,4067892⟩,
  ⟨3803840,4067779⟩,
  ⟨3803720,4067667⟩,
  ⟨3803601,4067555⟩,
  ⟨3803482,4067443⟩,
  ⟨3803363,4067330⟩,
  ⟨3803244,4067218⟩,
  ⟨3803124,4067106⟩,
  ⟨3803005,4066994⟩,
  ⟨3802886,4066882⟩
]

theorem screenA130300Block04128_04160 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04128 screenA130300Boundary04160 screenA130300Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4128 screenA130300Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04160_04192 : List CellEndpoint := [
  ⟨3802767,4066770⟩,
  ⟨3802648,4066658⟩,
  ⟨3802529,4066546⟩,
  ⟨3802410,4066434⟩,
  ⟨3802291,4066322⟩,
  ⟨3802172,4066210⟩,
  ⟨3802053,4066098⟩,
  ⟨3801934,4065986⟩,
  ⟨3801815,4065874⟩,
  ⟨3801697,4065762⟩,
  ⟨3801578,4065650⟩,
  ⟨3801459,4065538⟩,
  ⟨3801340,4065426⟩,
  ⟨3801221,4065315⟩,
  ⟨3801103,4065203⟩,
  ⟨3800984,4065091⟩,
  ⟨3800865,4064979⟩,
  ⟨3800747,4064868⟩,
  ⟨3800628,4064756⟩,
  ⟨3800509,4064644⟩,
  ⟨3800391,4064533⟩,
  ⟨3800272,4064421⟩,
  ⟨3800154,4064310⟩,
  ⟨3800035,4064198⟩,
  ⟨3799917,4064087⟩,
  ⟨3799798,4063975⟩,
  ⟨3799680,4063864⟩,
  ⟨3799562,4063752⟩,
  ⟨3799443,4063641⟩,
  ⟨3799325,4063529⟩,
  ⟨3799206,4063418⟩,
  ⟨3799088,4063307⟩
]

theorem screenA130300Block04160_04192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04160 screenA130300Boundary04192 screenA130300Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4160 screenA130300Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04192_04224 : List CellEndpoint := [
  ⟨3798970,4063195⟩,
  ⟨3798852,4063084⟩,
  ⟨3798733,4062973⟩,
  ⟨3798615,4062861⟩,
  ⟨3798497,4062750⟩,
  ⟨3798379,4062639⟩,
  ⟨3798261,4062528⟩,
  ⟨3798143,4062417⟩,
  ⟨3798025,4062305⟩,
  ⟨3797906,4062194⟩,
  ⟨3797788,4062083⟩,
  ⟨3797670,4061972⟩,
  ⟨3797552,4061861⟩,
  ⟨3797435,4061750⟩,
  ⟨3797317,4061639⟩,
  ⟨3797199,4061528⟩,
  ⟨3797081,4061417⟩,
  ⟨3796963,4061306⟩,
  ⟨3796845,4061195⟩,
  ⟨3796727,4061085⟩,
  ⟨3796610,4060974⟩,
  ⟨3796492,4060863⟩,
  ⟨3796374,4060752⟩,
  ⟨3796256,4060641⟩,
  ⟨3796139,4060530⟩,
  ⟨3796021,4060420⟩,
  ⟨3795903,4060309⟩,
  ⟨3795786,4060198⟩,
  ⟨3795668,4060088⟩,
  ⟨3795551,4059977⟩,
  ⟨3795433,4059866⟩,
  ⟨3795316,4059756⟩
]

theorem screenA130300Block04192_04224 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04192 screenA130300Boundary04224 screenA130300Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4192 screenA130300Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04224_04256 : List CellEndpoint := [
  ⟨3795198,4059645⟩,
  ⟨3795081,4059535⟩,
  ⟨3794963,4059424⟩,
  ⟨3794846,4059314⟩,
  ⟨3794728,4059203⟩,
  ⟨3794611,4059093⟩,
  ⟨3794494,4058982⟩,
  ⟨3794376,4058872⟩,
  ⟨3794259,4058761⟩,
  ⟨3794142,4058651⟩,
  ⟨3794025,4058541⟩,
  ⟨3793907,4058430⟩,
  ⟨3793790,4058320⟩,
  ⟨3793673,4058210⟩,
  ⟨3793556,4058100⟩,
  ⟨3793439,4057989⟩,
  ⟨3793322,4057879⟩,
  ⟨3793205,4057769⟩,
  ⟨3793088,4057659⟩,
  ⟨3792970,4057549⟩,
  ⟨3792853,4057439⟩,
  ⟨3792737,4057329⟩,
  ⟨3792620,4057218⟩,
  ⟨3792503,4057108⟩,
  ⟨3792386,4056998⟩,
  ⟨3792269,4056888⟩,
  ⟨3792152,4056778⟩,
  ⟨3792035,4056669⟩,
  ⟨3791918,4056559⟩,
  ⟨3791802,4056449⟩,
  ⟨3791685,4056339⟩,
  ⟨3791568,4056229⟩
]

theorem screenA130300Block04224_04256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04224 screenA130300Boundary04256 screenA130300Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4224 screenA130300Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04256_04288 : List CellEndpoint := [
  ⟨3791451,4056119⟩,
  ⟨3791335,4056009⟩,
  ⟨3791218,4055900⟩,
  ⟨3791101,4055790⟩,
  ⟨3790985,4055680⟩,
  ⟨3790868,4055570⟩,
  ⟨3790752,4055461⟩,
  ⟨3790635,4055351⟩,
  ⟨3790519,4055241⟩,
  ⟨3790402,4055132⟩,
  ⟨3790286,4055022⟩,
  ⟨3790169,4054913⟩,
  ⟨3790053,4054803⟩,
  ⟨3789936,4054693⟩,
  ⟨3789820,4054584⟩,
  ⟨3789704,4054474⟩,
  ⟨3789587,4054365⟩,
  ⟨3789471,4054256⟩,
  ⟨3789355,4054146⟩,
  ⟨3789239,4054037⟩,
  ⟨3789122,4053927⟩,
  ⟨3789006,4053818⟩,
  ⟨3788890,4053709⟩,
  ⟨3788774,4053599⟩,
  ⟨3788658,4053490⟩,
  ⟨3788542,4053381⟩,
  ⟨3788425,4053272⟩,
  ⟨3788309,4053162⟩,
  ⟨3788193,4053053⟩,
  ⟨3788077,4052944⟩,
  ⟨3787961,4052835⟩,
  ⟨3787845,4052726⟩
]

theorem screenA130300Block04256_04288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04256 screenA130300Boundary04288 screenA130300Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4256 screenA130300Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04288_04320 : List CellEndpoint := [
  ⟨3787729,4052617⟩,
  ⟨3787614,4052508⟩,
  ⟨3787498,4052399⟩,
  ⟨3787382,4052290⟩,
  ⟨3787266,4052181⟩,
  ⟨3787150,4052072⟩,
  ⟨3787034,4051963⟩,
  ⟨3786919,4051854⟩,
  ⟨3786803,4051745⟩,
  ⟨3786687,4051636⟩,
  ⟨3786571,4051527⟩,
  ⟨3786456,4051418⟩,
  ⟨3786340,4051309⟩,
  ⟨3786224,4051201⟩,
  ⟨3786109,4051092⟩,
  ⟨3785993,4050983⟩,
  ⟨3785878,4050874⟩,
  ⟨3785762,4050766⟩,
  ⟨3785647,4050657⟩,
  ⟨3785531,4050548⟩,
  ⟨3785416,4050440⟩,
  ⟨3785300,4050331⟩,
  ⟨3785185,4050222⟩,
  ⟨3785069,4050114⟩,
  ⟨3784954,4050005⟩,
  ⟨3784839,4049897⟩,
  ⟨3784723,4049788⟩,
  ⟨3784608,4049680⟩,
  ⟨3784493,4049571⟩,
  ⟨3784377,4049463⟩,
  ⟨3784262,4049354⟩,
  ⟨3784147,4049246⟩
]

theorem screenA130300Block04288_04320 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04288 screenA130300Boundary04320 screenA130300Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4288 screenA130300Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04320_04352 : List CellEndpoint := [
  ⟨3784032,4049138⟩,
  ⟨3783917,4049029⟩,
  ⟨3783802,4048921⟩,
  ⟨3783686,4048813⟩,
  ⟨3783571,4048704⟩,
  ⟨3783456,4048596⟩,
  ⟨3783341,4048488⟩,
  ⟨3783226,4048380⟩,
  ⟨3783111,4048272⟩,
  ⟨3782996,4048163⟩,
  ⟨3782881,4048055⟩,
  ⟨3782766,4047947⟩,
  ⟨3782651,4047839⟩,
  ⟨3782537,4047731⟩,
  ⟨3782422,4047623⟩,
  ⟨3782307,4047515⟩,
  ⟨3782192,4047407⟩,
  ⟨3782077,4047299⟩,
  ⟨3781963,4047191⟩,
  ⟨3781848,4047083⟩,
  ⟨3781733,4046975⟩,
  ⟨3781618,4046867⟩,
  ⟨3781504,4046759⟩,
  ⟨3781389,4046651⟩,
  ⟨3781274,4046544⟩,
  ⟨3781160,4046436⟩,
  ⟨3781045,4046328⟩,
  ⟨3780931,4046220⟩,
  ⟨3780816,4046112⟩,
  ⟨3780702,4046005⟩,
  ⟨3780587,4045897⟩,
  ⟨3780473,4045789⟩
]

theorem screenA130300Block04320_04352 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04320 screenA130300Boundary04352 screenA130300Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4320 screenA130300Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04352_04384 : List CellEndpoint := [
  ⟨3780358,4045682⟩,
  ⟨3780244,4045574⟩,
  ⟨3780129,4045466⟩,
  ⟨3780015,4045359⟩,
  ⟨3779901,4045251⟩,
  ⟨3779786,4045144⟩,
  ⟨3779672,4045036⟩,
  ⟨3779558,4044929⟩,
  ⟨3779444,4044821⟩,
  ⟨3779329,4044714⟩,
  ⟨3779215,4044606⟩,
  ⟨3779101,4044499⟩,
  ⟨3778987,4044391⟩,
  ⟨3778873,4044284⟩,
  ⟨3778759,4044177⟩,
  ⟨3778644,4044069⟩,
  ⟨3778530,4043962⟩,
  ⟨3778416,4043855⟩,
  ⟨3778302,4043748⟩,
  ⟨3778188,4043640⟩,
  ⟨3778074,4043533⟩,
  ⟨3777960,4043426⟩,
  ⟨3777846,4043319⟩,
  ⟨3777733,4043212⟩,
  ⟨3777619,4043104⟩,
  ⟨3777505,4042997⟩,
  ⟨3777391,4042890⟩,
  ⟨3777277,4042783⟩,
  ⟨3777163,4042676⟩,
  ⟨3777050,4042569⟩,
  ⟨3776936,4042462⟩,
  ⟨3776822,4042355⟩
]

theorem screenA130300Block04352_04384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04352 screenA130300Boundary04384 screenA130300Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4352 screenA130300Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04384_04416 : List CellEndpoint := [
  ⟨3776708,4042248⟩,
  ⟨3776595,4042141⟩,
  ⟨3776481,4042034⟩,
  ⟨3776367,4041928⟩,
  ⟨3776254,4041821⟩,
  ⟨3776140,4041714⟩,
  ⟨3776027,4041607⟩,
  ⟨3775913,4041500⟩,
  ⟨3775800,4041393⟩,
  ⟨3775686,4041287⟩,
  ⟨3775573,4041180⟩,
  ⟨3775459,4041073⟩,
  ⟨3775346,4040967⟩,
  ⟨3775232,4040860⟩,
  ⟨3775119,4040753⟩,
  ⟨3775006,4040647⟩,
  ⟨3774892,4040540⟩,
  ⟨3774779,4040433⟩,
  ⟨3774666,4040327⟩,
  ⟨3774552,4040220⟩,
  ⟨3774439,4040114⟩,
  ⟨3774326,4040007⟩,
  ⟨3774213,4039901⟩,
  ⟨3774099,4039794⟩,
  ⟨3773986,4039688⟩,
  ⟨3773873,4039582⟩,
  ⟨3773760,4039475⟩,
  ⟨3773647,4039369⟩,
  ⟨3773534,4039262⟩,
  ⟨3773421,4039156⟩,
  ⟨3773308,4039050⟩,
  ⟨3773195,4038943⟩
]

theorem screenA130300Block04384_04416 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04384 screenA130300Boundary04416 screenA130300Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4384 screenA130300Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04416_04448 : List CellEndpoint := [
  ⟨3773082,4038837⟩,
  ⟨3772969,4038731⟩,
  ⟨3772856,4038625⟩,
  ⟨3772743,4038519⟩,
  ⟨3772630,4038412⟩,
  ⟨3772517,4038306⟩,
  ⟨3772404,4038200⟩,
  ⟨3772292,4038094⟩,
  ⟨3772179,4037988⟩,
  ⟨3772066,4037882⟩,
  ⟨3771953,4037776⟩,
  ⟨3771841,4037670⟩,
  ⟨3771728,4037564⟩,
  ⟨3771615,4037458⟩,
  ⟨3771502,4037352⟩,
  ⟨3771390,4037246⟩,
  ⟨3771277,4037140⟩,
  ⟨3771165,4037034⟩,
  ⟨3771052,4036928⟩,
  ⟨3770939,4036822⟩,
  ⟨3770827,4036717⟩,
  ⟨3770714,4036611⟩,
  ⟨3770602,4036505⟩,
  ⟨3770489,4036399⟩,
  ⟨3770377,4036293⟩,
  ⟨3770265,4036188⟩,
  ⟨3770152,4036082⟩,
  ⟨3770040,4035976⟩,
  ⟨3769927,4035871⟩,
  ⟨3769815,4035765⟩,
  ⟨3769703,4035659⟩,
  ⟨3769591,4035554⟩
]

theorem screenA130300Block04416_04448 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04416 screenA130300Boundary04448 screenA130300Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4416 screenA130300Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04448_04480 : List CellEndpoint := [
  ⟨3769478,4035448⟩,
  ⟨3769366,4035343⟩,
  ⟨3769254,4035237⟩,
  ⟨3769142,4035132⟩,
  ⟨3769029,4035026⟩,
  ⟨3768917,4034921⟩,
  ⟨3768805,4034815⟩,
  ⟨3768693,4034710⟩,
  ⟨3768581,4034604⟩,
  ⟨3768469,4034499⟩,
  ⟨3768357,4034394⟩,
  ⟨3768245,4034288⟩,
  ⟨3768133,4034183⟩,
  ⟨3768021,4034078⟩,
  ⟨3767909,4033972⟩,
  ⟨3767797,4033867⟩,
  ⟨3767685,4033762⟩,
  ⟨3767573,4033657⟩,
  ⟨3767461,4033552⟩,
  ⟨3767349,4033446⟩,
  ⟨3767238,4033341⟩,
  ⟨3767126,4033236⟩,
  ⟨3767014,4033131⟩,
  ⟨3766902,4033026⟩,
  ⟨3766791,4032921⟩,
  ⟨3766679,4032816⟩,
  ⟨3766567,4032711⟩,
  ⟨3766456,4032606⟩,
  ⟨3766344,4032501⟩,
  ⟨3766232,4032396⟩,
  ⟨3766121,4032291⟩,
  ⟨3766009,4032186⟩
]

theorem screenA130300Block04448_04480 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04448 screenA130300Boundary04480 screenA130300Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4448 screenA130300Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04480_04512 : List CellEndpoint := [
  ⟨3765897,4032081⟩,
  ⟨3765786,4031976⟩,
  ⟨3765674,4031871⟩,
  ⟨3765563,4031766⟩,
  ⟨3765451,4031662⟩,
  ⟨3765340,4031557⟩,
  ⟨3765229,4031452⟩,
  ⟨3765117,4031347⟩,
  ⟨3765006,4031243⟩,
  ⟨3764894,4031138⟩,
  ⟨3764783,4031033⟩,
  ⟨3764672,4030929⟩,
  ⟨3764560,4030824⟩,
  ⟨3764449,4030719⟩,
  ⟨3764338,4030615⟩,
  ⟨3764227,4030510⟩,
  ⟨3764116,4030405⟩,
  ⟨3764004,4030301⟩,
  ⟨3763893,4030196⟩,
  ⟨3763782,4030092⟩,
  ⟨3763671,4029987⟩,
  ⟨3763560,4029883⟩,
  ⟨3763449,4029779⟩,
  ⟨3763338,4029674⟩,
  ⟨3763227,4029570⟩,
  ⟨3763116,4029465⟩,
  ⟨3763005,4029361⟩,
  ⟨3762894,4029257⟩,
  ⟨3762783,4029152⟩,
  ⟨3762672,4029048⟩,
  ⟨3762561,4028944⟩,
  ⟨3762450,4028840⟩
]

theorem screenA130300Block04480_04512 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04480 screenA130300Boundary04512 screenA130300Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4480 screenA130300Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04512_04544 : List CellEndpoint := [
  ⟨3762339,4028735⟩,
  ⟨3762228,4028631⟩,
  ⟨3762117,4028527⟩,
  ⟨3762007,4028423⟩,
  ⟨3761896,4028319⟩,
  ⟨3761785,4028214⟩,
  ⟨3761674,4028110⟩,
  ⟨3761564,4028006⟩,
  ⟨3761453,4027902⟩,
  ⟨3761342,4027798⟩,
  ⟨3761232,4027694⟩,
  ⟨3761121,4027590⟩,
  ⟨3761010,4027486⟩,
  ⟨3760900,4027382⟩,
  ⟨3760789,4027278⟩,
  ⟨3760679,4027174⟩,
  ⟨3760568,4027070⟩,
  ⟨3760458,4026966⟩,
  ⟨3760347,4026863⟩,
  ⟨3760237,4026759⟩,
  ⟨3760126,4026655⟩,
  ⟨3760016,4026551⟩,
  ⟨3759906,4026447⟩,
  ⟨3759795,4026344⟩,
  ⟨3759685,4026240⟩,
  ⟨3759574,4026136⟩,
  ⟨3759464,4026032⟩,
  ⟨3759354,4025929⟩,
  ⟨3759244,4025825⟩,
  ⟨3759133,4025721⟩,
  ⟨3759023,4025618⟩,
  ⟨3758913,4025514⟩
]

theorem screenA130300Block04512_04544 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04512 screenA130300Boundary04544 screenA130300Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4512 screenA130300Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04544_04576 : List CellEndpoint := [
  ⟨3758803,4025411⟩,
  ⟨3758693,4025307⟩,
  ⟨3758582,4025204⟩,
  ⟨3758472,4025100⟩,
  ⟨3758362,4024997⟩,
  ⟨3758252,4024893⟩,
  ⟨3758142,4024790⟩,
  ⟨3758032,4024686⟩,
  ⟨3757922,4024583⟩,
  ⟨3757812,4024479⟩,
  ⟨3757702,4024376⟩,
  ⟨3757592,4024273⟩,
  ⟨3757482,4024169⟩,
  ⟨3757372,4024066⟩,
  ⟨3757262,4023963⟩,
  ⟨3757153,4023859⟩,
  ⟨3757043,4023756⟩,
  ⟨3756933,4023653⟩,
  ⟨3756823,4023550⟩,
  ⟨3756713,4023447⟩,
  ⟨3756604,4023343⟩,
  ⟨3756494,4023240⟩,
  ⟨3756384,4023137⟩,
  ⟨3756275,4023034⟩,
  ⟨3756165,4022931⟩,
  ⟨3756055,4022828⟩,
  ⟨3755946,4022725⟩,
  ⟨3755836,4022622⟩,
  ⟨3755726,4022519⟩,
  ⟨3755617,4022416⟩,
  ⟨3755507,4022313⟩,
  ⟨3755398,4022210⟩
]

theorem screenA130300Block04544_04576 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04544 screenA130300Boundary04576 screenA130300Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4544 screenA130300Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04576_04608 : List CellEndpoint := [
  ⟨3755288,4022107⟩,
  ⟨3755179,4022004⟩,
  ⟨3755069,4021901⟩,
  ⟨3754960,4021798⟩,
  ⟨3754850,4021695⟩,
  ⟨3754741,4021593⟩,
  ⟨3754632,4021490⟩,
  ⟨3754522,4021387⟩,
  ⟨3754413,4021284⟩,
  ⟨3754304,4021181⟩,
  ⟨3754194,4021079⟩,
  ⟨3754085,4020976⟩,
  ⟨3753976,4020873⟩,
  ⟨3753867,4020771⟩,
  ⟨3753757,4020668⟩,
  ⟨3753648,4020565⟩,
  ⟨3753539,4020463⟩,
  ⟨3753430,4020360⟩,
  ⟨3753321,4020258⟩,
  ⟨3753212,4020155⟩,
  ⟨3753103,4020053⟩,
  ⟨3752994,4019950⟩,
  ⟨3752885,4019848⟩,
  ⟨3752775,4019745⟩,
  ⟨3752666,4019643⟩,
  ⟨3752558,4019540⟩,
  ⟨3752449,4019438⟩,
  ⟨3752340,4019335⟩,
  ⟨3752231,4019233⟩,
  ⟨3752122,4019131⟩,
  ⟨3752013,4019028⟩,
  ⟨3751904,4018926⟩
]

theorem screenA130300Block04576_04608 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04576 screenA130300Boundary04608 screenA130300Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 4576 screenA130300Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows04096_04160 : List CellEndpoint := screenA130300Rows04096_04128++screenA130300Rows04128_04160
theorem screenA130300Block04096_04160 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04096 screenA130300Boundary04160 screenA130300Rows04096_04160 :=
  screenA130300Block04096_04128.append screenA130300Block04128_04160

def screenA130300Rows04160_04224 : List CellEndpoint := screenA130300Rows04160_04192++screenA130300Rows04192_04224
theorem screenA130300Block04160_04224 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04160 screenA130300Boundary04224 screenA130300Rows04160_04224 :=
  screenA130300Block04160_04192.append screenA130300Block04192_04224

def screenA130300Rows04096_04224 : List CellEndpoint := screenA130300Rows04096_04160++screenA130300Rows04160_04224
theorem screenA130300Block04096_04224 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04096 screenA130300Boundary04224 screenA130300Rows04096_04224 :=
  screenA130300Block04096_04160.append screenA130300Block04160_04224

def screenA130300Rows04224_04288 : List CellEndpoint := screenA130300Rows04224_04256++screenA130300Rows04256_04288
theorem screenA130300Block04224_04288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04224 screenA130300Boundary04288 screenA130300Rows04224_04288 :=
  screenA130300Block04224_04256.append screenA130300Block04256_04288

def screenA130300Rows04288_04352 : List CellEndpoint := screenA130300Rows04288_04320++screenA130300Rows04320_04352
theorem screenA130300Block04288_04352 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04288 screenA130300Boundary04352 screenA130300Rows04288_04352 :=
  screenA130300Block04288_04320.append screenA130300Block04320_04352

def screenA130300Rows04224_04352 : List CellEndpoint := screenA130300Rows04224_04288++screenA130300Rows04288_04352
theorem screenA130300Block04224_04352 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04224 screenA130300Boundary04352 screenA130300Rows04224_04352 :=
  screenA130300Block04224_04288.append screenA130300Block04288_04352

def screenA130300Rows04096_04352 : List CellEndpoint := screenA130300Rows04096_04224++screenA130300Rows04224_04352
theorem screenA130300Block04096_04352 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04096 screenA130300Boundary04352 screenA130300Rows04096_04352 :=
  screenA130300Block04096_04224.append screenA130300Block04224_04352

def screenA130300Rows04352_04416 : List CellEndpoint := screenA130300Rows04352_04384++screenA130300Rows04384_04416
theorem screenA130300Block04352_04416 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04352 screenA130300Boundary04416 screenA130300Rows04352_04416 :=
  screenA130300Block04352_04384.append screenA130300Block04384_04416

def screenA130300Rows04416_04480 : List CellEndpoint := screenA130300Rows04416_04448++screenA130300Rows04448_04480
theorem screenA130300Block04416_04480 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04416 screenA130300Boundary04480 screenA130300Rows04416_04480 :=
  screenA130300Block04416_04448.append screenA130300Block04448_04480

def screenA130300Rows04352_04480 : List CellEndpoint := screenA130300Rows04352_04416++screenA130300Rows04416_04480
theorem screenA130300Block04352_04480 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04352 screenA130300Boundary04480 screenA130300Rows04352_04480 :=
  screenA130300Block04352_04416.append screenA130300Block04416_04480

def screenA130300Rows04480_04544 : List CellEndpoint := screenA130300Rows04480_04512++screenA130300Rows04512_04544
theorem screenA130300Block04480_04544 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04480 screenA130300Boundary04544 screenA130300Rows04480_04544 :=
  screenA130300Block04480_04512.append screenA130300Block04512_04544

def screenA130300Rows04544_04608 : List CellEndpoint := screenA130300Rows04544_04576++screenA130300Rows04576_04608
theorem screenA130300Block04544_04608 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04544 screenA130300Boundary04608 screenA130300Rows04544_04608 :=
  screenA130300Block04544_04576.append screenA130300Block04576_04608

def screenA130300Rows04480_04608 : List CellEndpoint := screenA130300Rows04480_04544++screenA130300Rows04544_04608
theorem screenA130300Block04480_04608 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04480 screenA130300Boundary04608 screenA130300Rows04480_04608 :=
  screenA130300Block04480_04544.append screenA130300Block04544_04608

def screenA130300Rows04352_04608 : List CellEndpoint := screenA130300Rows04352_04480++screenA130300Rows04480_04608
theorem screenA130300Block04352_04608 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04352 screenA130300Boundary04608 screenA130300Rows04352_04608 :=
  screenA130300Block04352_04480.append screenA130300Block04480_04608

def screenA130300Rows04096_04608 : List CellEndpoint := screenA130300Rows04096_04352++screenA130300Rows04352_04608
theorem screenA130300Block04096_04608 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04096 screenA130300Boundary04608 screenA130300Rows04096_04608 :=
  screenA130300Block04096_04352.append screenA130300Block04352_04608

end V8.RealModel.ScreenGrid
