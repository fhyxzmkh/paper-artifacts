import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows04096_04128 : List CellEndpoint := [
  ⟨3955514,4210829⟩,
  ⟨3955398,4210718⟩,
  ⟨3955281,4210608⟩,
  ⟨3955164,4210498⟩,
  ⟨3955048,4210388⟩,
  ⟨3954931,4210277⟩,
  ⟨3954815,4210167⟩,
  ⟨3954698,4210057⟩,
  ⟨3954581,4209947⟩,
  ⟨3954465,4209837⟩,
  ⟨3954349,4209727⟩,
  ⟨3954232,4209617⟩,
  ⟨3954116,4209507⟩,
  ⟨3953999,4209397⟩,
  ⟨3953883,4209287⟩,
  ⟨3953767,4209177⟩,
  ⟨3953650,4209067⟩,
  ⟨3953534,4208957⟩,
  ⟨3953418,4208847⟩,
  ⟨3953302,4208737⟩,
  ⟨3953185,4208628⟩,
  ⟨3953069,4208518⟩,
  ⟨3952953,4208408⟩,
  ⟨3952837,4208298⟩,
  ⟨3952721,4208188⟩,
  ⟨3952605,4208079⟩,
  ⟨3952489,4207969⟩,
  ⟨3952373,4207859⟩,
  ⟨3952257,4207750⟩,
  ⟨3952141,4207640⟩,
  ⟨3952025,4207531⟩,
  ⟨3951909,4207421⟩
]

theorem screenA230300Block04096_04128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04096 screenA230300Boundary04128 screenA230300Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4096 screenA230300Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04128_04160 : List CellEndpoint := [
  ⟨3951793,4207312⟩,
  ⟨3951677,4207202⟩,
  ⟨3951561,4207093⟩,
  ⟨3951445,4206983⟩,
  ⟨3951329,4206874⟩,
  ⟨3951214,4206764⟩,
  ⟨3951098,4206655⟩,
  ⟨3950982,4206545⟩,
  ⟨3950866,4206436⟩,
  ⟨3950751,4206327⟩,
  ⟨3950635,4206217⟩,
  ⟨3950519,4206108⟩,
  ⟨3950404,4205999⟩,
  ⟨3950288,4205890⟩,
  ⟨3950173,4205781⟩,
  ⟨3950057,4205671⟩,
  ⟨3949942,4205562⟩,
  ⟨3949826,4205453⟩,
  ⟨3949711,4205344⟩,
  ⟨3949595,4205235⟩,
  ⟨3949480,4205126⟩,
  ⟨3949364,4205017⟩,
  ⟨3949249,4204908⟩,
  ⟨3949134,4204799⟩,
  ⟨3949018,4204690⟩,
  ⟨3948903,4204581⟩,
  ⟨3948788,4204472⟩,
  ⟨3948673,4204363⟩,
  ⟨3948557,4204254⟩,
  ⟨3948442,4204145⟩,
  ⟨3948327,4204036⟩,
  ⟨3948212,4203928⟩
]

theorem screenA230300Block04128_04160 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04128 screenA230300Boundary04160 screenA230300Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4128 screenA230300Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04160_04192 : List CellEndpoint := [
  ⟨3948097,4203819⟩,
  ⟨3947982,4203710⟩,
  ⟨3947867,4203601⟩,
  ⟨3947752,4203493⟩,
  ⟨3947637,4203384⟩,
  ⟨3947522,4203275⟩,
  ⟨3947407,4203167⟩,
  ⟨3947292,4203058⟩,
  ⟨3947177,4202950⟩,
  ⟨3947062,4202841⟩,
  ⟨3946947,4202732⟩,
  ⟨3946832,4202624⟩,
  ⟨3946717,4202515⟩,
  ⟨3946603,4202407⟩,
  ⟨3946488,4202299⟩,
  ⟨3946373,4202190⟩,
  ⟨3946258,4202082⟩,
  ⟨3946144,4201973⟩,
  ⟨3946029,4201865⟩,
  ⟨3945914,4201757⟩,
  ⟨3945800,4201648⟩,
  ⟨3945685,4201540⟩,
  ⟨3945571,4201432⟩,
  ⟨3945456,4201324⟩,
  ⟨3945341,4201215⟩,
  ⟨3945227,4201107⟩,
  ⟨3945112,4200999⟩,
  ⟨3944998,4200891⟩,
  ⟨3944884,4200783⟩,
  ⟨3944769,4200675⟩,
  ⟨3944655,4200567⟩,
  ⟨3944540,4200458⟩
]

theorem screenA230300Block04160_04192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04160 screenA230300Boundary04192 screenA230300Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4160 screenA230300Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04192_04224 : List CellEndpoint := [
  ⟨3944426,4200350⟩,
  ⟨3944312,4200242⟩,
  ⟨3944198,4200134⟩,
  ⟨3944083,4200027⟩,
  ⟨3943969,4199919⟩,
  ⟨3943855,4199811⟩,
  ⟨3943741,4199703⟩,
  ⟨3943626,4199595⟩,
  ⟨3943512,4199487⟩,
  ⟨3943398,4199379⟩,
  ⟨3943284,4199271⟩,
  ⟨3943170,4199164⟩,
  ⟨3943056,4199056⟩,
  ⟨3942942,4198948⟩,
  ⟨3942828,4198841⟩,
  ⟨3942714,4198733⟩,
  ⟨3942600,4198625⟩,
  ⟨3942486,4198518⟩,
  ⟨3942372,4198410⟩,
  ⟨3942258,4198302⟩,
  ⟨3942145,4198195⟩,
  ⟨3942031,4198087⟩,
  ⟨3941917,4197980⟩,
  ⟨3941803,4197872⟩,
  ⟨3941689,4197765⟩,
  ⟨3941576,4197657⟩,
  ⟨3941462,4197550⟩,
  ⟨3941348,4197442⟩,
  ⟨3941235,4197335⟩,
  ⟨3941121,4197228⟩,
  ⟨3941007,4197120⟩,
  ⟨3940894,4197013⟩
]

theorem screenA230300Block04192_04224 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04192 screenA230300Boundary04224 screenA230300Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4192 screenA230300Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04224_04256 : List CellEndpoint := [
  ⟨3940780,4196906⟩,
  ⟨3940667,4196799⟩,
  ⟨3940553,4196691⟩,
  ⟨3940440,4196584⟩,
  ⟨3940326,4196477⟩,
  ⟨3940213,4196370⟩,
  ⟨3940099,4196263⟩,
  ⟨3939986,4196155⟩,
  ⟨3939873,4196048⟩,
  ⟨3939759,4195941⟩,
  ⟨3939646,4195834⟩,
  ⟨3939533,4195727⟩,
  ⟨3939419,4195620⟩,
  ⟨3939306,4195513⟩,
  ⟨3939193,4195406⟩,
  ⟨3939080,4195299⟩,
  ⟨3938967,4195192⟩,
  ⟨3938853,4195085⟩,
  ⟨3938740,4194979⟩,
  ⟨3938627,4194872⟩,
  ⟨3938514,4194765⟩,
  ⟨3938401,4194658⟩,
  ⟨3938288,4194551⟩,
  ⟨3938175,4194444⟩,
  ⟨3938062,4194338⟩,
  ⟨3937949,4194231⟩,
  ⟨3937836,4194124⟩,
  ⟨3937723,4194018⟩,
  ⟨3937610,4193911⟩,
  ⟨3937497,4193804⟩,
  ⟨3937385,4193698⟩,
  ⟨3937272,4193591⟩
]

theorem screenA230300Block04224_04256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04224 screenA230300Boundary04256 screenA230300Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4224 screenA230300Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04256_04288 : List CellEndpoint := [
  ⟨3937159,4193485⟩,
  ⟨3937046,4193378⟩,
  ⟨3936933,4193272⟩,
  ⟨3936821,4193165⟩,
  ⟨3936708,4193059⟩,
  ⟨3936595,4192952⟩,
  ⟨3936483,4192846⟩,
  ⟨3936370,4192739⟩,
  ⟨3936257,4192633⟩,
  ⟨3936145,4192527⟩,
  ⟨3936032,4192420⟩,
  ⟨3935920,4192314⟩,
  ⟨3935807,4192208⟩,
  ⟨3935695,4192101⟩,
  ⟨3935582,4191995⟩,
  ⟨3935470,4191889⟩,
  ⟨3935357,4191783⟩,
  ⟨3935245,4191677⟩,
  ⟨3935132,4191570⟩,
  ⟨3935020,4191464⟩,
  ⟨3934908,4191358⟩,
  ⟨3934795,4191252⟩,
  ⟨3934683,4191146⟩,
  ⟨3934571,4191040⟩,
  ⟨3934459,4190934⟩,
  ⟨3934346,4190828⟩,
  ⟨3934234,4190722⟩,
  ⟨3934122,4190616⟩,
  ⟨3934010,4190510⟩,
  ⟨3933898,4190404⟩,
  ⟨3933786,4190298⟩,
  ⟨3933674,4190192⟩
]

theorem screenA230300Block04256_04288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04256 screenA230300Boundary04288 screenA230300Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4256 screenA230300Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04288_04320 : List CellEndpoint := [
  ⟨3933562,4190087⟩,
  ⟨3933450,4189981⟩,
  ⟨3933338,4189875⟩,
  ⟨3933226,4189769⟩,
  ⟨3933114,4189663⟩,
  ⟨3933002,4189558⟩,
  ⟨3932890,4189452⟩,
  ⟨3932778,4189346⟩,
  ⟨3932666,4189241⟩,
  ⟨3932554,4189135⟩,
  ⟨3932442,4189029⟩,
  ⟨3932331,4188924⟩,
  ⟨3932219,4188818⟩,
  ⟨3932107,4188713⟩,
  ⟨3931995,4188607⟩,
  ⟨3931884,4188502⟩,
  ⟨3931772,4188396⟩,
  ⟨3931660,4188291⟩,
  ⟨3931549,4188185⟩,
  ⟨3931437,4188080⟩,
  ⟨3931325,4187974⟩,
  ⟨3931214,4187869⟩,
  ⟨3931102,4187764⟩,
  ⟨3930991,4187658⟩,
  ⟨3930879,4187553⟩,
  ⟨3930768,4187448⟩,
  ⟨3930656,4187342⟩,
  ⟨3930545,4187237⟩,
  ⟨3930434,4187132⟩,
  ⟨3930322,4187027⟩,
  ⟨3930211,4186922⟩,
  ⟨3930100,4186816⟩
]

theorem screenA230300Block04288_04320 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04288 screenA230300Boundary04320 screenA230300Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4288 screenA230300Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04320_04352 : List CellEndpoint := [
  ⟨3929988,4186711⟩,
  ⟨3929877,4186606⟩,
  ⟨3929766,4186501⟩,
  ⟨3929654,4186396⟩,
  ⟨3929543,4186291⟩,
  ⟨3929432,4186186⟩,
  ⟨3929321,4186081⟩,
  ⟨3929210,4185976⟩,
  ⟨3929099,4185871⟩,
  ⟨3928987,4185766⟩,
  ⟨3928876,4185661⟩,
  ⟨3928765,4185556⟩,
  ⟨3928654,4185451⟩,
  ⟨3928543,4185346⟩,
  ⟨3928432,4185242⟩,
  ⟨3928321,4185137⟩,
  ⟨3928210,4185032⟩,
  ⟨3928099,4184927⟩,
  ⟨3927988,4184822⟩,
  ⟨3927878,4184718⟩,
  ⟨3927767,4184613⟩,
  ⟨3927656,4184508⟩,
  ⟨3927545,4184404⟩,
  ⟨3927434,4184299⟩,
  ⟨3927324,4184194⟩,
  ⟨3927213,4184090⟩,
  ⟨3927102,4183985⟩,
  ⟨3926991,4183881⟩,
  ⟨3926881,4183776⟩,
  ⟨3926770,4183672⟩,
  ⟨3926659,4183567⟩,
  ⟨3926549,4183463⟩
]

theorem screenA230300Block04320_04352 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04320 screenA230300Boundary04352 screenA230300Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4320 screenA230300Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04352_04384 : List CellEndpoint := [
  ⟨3926438,4183358⟩,
  ⟨3926328,4183254⟩,
  ⟨3926217,4183150⟩,
  ⟨3926107,4183045⟩,
  ⟨3925996,4182941⟩,
  ⟨3925886,4182836⟩,
  ⟨3925775,4182732⟩,
  ⟨3925665,4182628⟩,
  ⟨3925554,4182524⟩,
  ⟨3925444,4182419⟩,
  ⟨3925334,4182315⟩,
  ⟨3925223,4182211⟩,
  ⟨3925113,4182107⟩,
  ⟨3925003,4182003⟩,
  ⟨3924892,4181898⟩,
  ⟨3924782,4181794⟩,
  ⟨3924672,4181690⟩,
  ⟨3924562,4181586⟩,
  ⟨3924452,4181482⟩,
  ⟨3924341,4181378⟩,
  ⟨3924231,4181274⟩,
  ⟨3924121,4181170⟩,
  ⟨3924011,4181066⟩,
  ⟨3923901,4180962⟩,
  ⟨3923791,4180858⟩,
  ⟨3923681,4180754⟩,
  ⟨3923571,4180651⟩,
  ⟨3923461,4180547⟩,
  ⟨3923351,4180443⟩,
  ⟨3923241,4180339⟩,
  ⟨3923131,4180235⟩,
  ⟨3923021,4180131⟩
]

theorem screenA230300Block04352_04384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04352 screenA230300Boundary04384 screenA230300Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4352 screenA230300Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04384_04416 : List CellEndpoint := [
  ⟨3922911,4180028⟩,
  ⟨3922801,4179924⟩,
  ⟨3922692,4179820⟩,
  ⟨3922582,4179717⟩,
  ⟨3922472,4179613⟩,
  ⟨3922362,4179509⟩,
  ⟨3922253,4179406⟩,
  ⟨3922143,4179302⟩,
  ⟨3922033,4179198⟩,
  ⟨3921924,4179095⟩,
  ⟨3921814,4178991⟩,
  ⟨3921704,4178888⟩,
  ⟨3921595,4178784⟩,
  ⟨3921485,4178681⟩,
  ⟨3921376,4178577⟩,
  ⟨3921266,4178474⟩,
  ⟨3921156,4178371⟩,
  ⟨3921047,4178267⟩,
  ⟨3920937,4178164⟩,
  ⟨3920828,4178060⟩,
  ⟨3920719,4177957⟩,
  ⟨3920609,4177854⟩,
  ⟨3920500,4177751⟩,
  ⟨3920390,4177647⟩,
  ⟨3920281,4177544⟩,
  ⟨3920172,4177441⟩,
  ⟨3920063,4177338⟩,
  ⟨3919953,4177234⟩,
  ⟨3919844,4177131⟩,
  ⟨3919735,4177028⟩,
  ⟨3919626,4176925⟩,
  ⟨3919516,4176822⟩
]

theorem screenA230300Block04384_04416 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04384 screenA230300Boundary04416 screenA230300Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4384 screenA230300Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04416_04448 : List CellEndpoint := [
  ⟨3919407,4176719⟩,
  ⟨3919298,4176616⟩,
  ⟨3919189,4176513⟩,
  ⟨3919080,4176410⟩,
  ⟨3918971,4176307⟩,
  ⟨3918862,4176204⟩,
  ⟨3918753,4176101⟩,
  ⟨3918644,4175998⟩,
  ⟨3918535,4175895⟩,
  ⟨3918426,4175792⟩,
  ⟨3918317,4175689⟩,
  ⟨3918208,4175586⟩,
  ⟨3918099,4175484⟩,
  ⟨3917990,4175381⟩,
  ⟨3917881,4175278⟩,
  ⟨3917772,4175175⟩,
  ⟨3917664,4175072⟩,
  ⟨3917555,4174970⟩,
  ⟨3917446,4174867⟩,
  ⟨3917337,4174764⟩,
  ⟨3917229,4174662⟩,
  ⟨3917120,4174559⟩,
  ⟨3917011,4174456⟩,
  ⟨3916903,4174354⟩,
  ⟨3916794,4174251⟩,
  ⟨3916685,4174149⟩,
  ⟨3916577,4174046⟩,
  ⟨3916468,4173944⟩,
  ⟨3916360,4173841⟩,
  ⟨3916251,4173739⟩,
  ⟨3916143,4173636⟩,
  ⟨3916034,4173534⟩
]

theorem screenA230300Block04416_04448 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04416 screenA230300Boundary04448 screenA230300Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4416 screenA230300Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04448_04480 : List CellEndpoint := [
  ⟨3915926,4173431⟩,
  ⟨3915817,4173329⟩,
  ⟨3915709,4173227⟩,
  ⟨3915600,4173124⟩,
  ⟨3915492,4173022⟩,
  ⟨3915384,4172920⟩,
  ⟨3915275,4172817⟩,
  ⟨3915167,4172715⟩,
  ⟨3915059,4172613⟩,
  ⟨3914950,4172511⟩,
  ⟨3914842,4172409⟩,
  ⟨3914734,4172306⟩,
  ⟨3914626,4172204⟩,
  ⟨3914518,4172102⟩,
  ⟨3914409,4172000⟩,
  ⟨3914301,4171898⟩,
  ⟨3914193,4171796⟩,
  ⟨3914085,4171694⟩,
  ⟨3913977,4171592⟩,
  ⟨3913869,4171490⟩,
  ⟨3913761,4171388⟩,
  ⟨3913653,4171286⟩,
  ⟨3913545,4171184⟩,
  ⟨3913437,4171082⟩,
  ⟨3913329,4170980⟩,
  ⟨3913221,4170878⟩,
  ⟨3913113,4170776⟩,
  ⟨3913005,4170674⟩,
  ⟨3912897,4170573⟩,
  ⟨3912790,4170471⟩,
  ⟨3912682,4170369⟩,
  ⟨3912574,4170267⟩
]

theorem screenA230300Block04448_04480 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04448 screenA230300Boundary04480 screenA230300Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4448 screenA230300Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04480_04512 : List CellEndpoint := [
  ⟨3912466,4170165⟩,
  ⟨3912359,4170064⟩,
  ⟨3912251,4169962⟩,
  ⟨3912143,4169860⟩,
  ⟨3912035,4169759⟩,
  ⟨3911928,4169657⟩,
  ⟨3911820,4169555⟩,
  ⟨3911712,4169454⟩,
  ⟨3911605,4169352⟩,
  ⟨3911497,4169251⟩,
  ⟨3911390,4169149⟩,
  ⟨3911282,4169048⟩,
  ⟨3911175,4168946⟩,
  ⟨3911067,4168845⟩,
  ⟨3910960,4168743⟩,
  ⟨3910852,4168642⟩,
  ⟨3910745,4168540⟩,
  ⟨3910637,4168439⟩,
  ⟨3910530,4168337⟩,
  ⟨3910423,4168236⟩,
  ⟨3910315,4168135⟩,
  ⟨3910208,4168033⟩,
  ⟨3910101,4167932⟩,
  ⟨3909993,4167831⟩,
  ⟨3909886,4167730⟩,
  ⟨3909779,4167628⟩,
  ⟨3909672,4167527⟩,
  ⟨3909564,4167426⟩,
  ⟨3909457,4167325⟩,
  ⟨3909350,4167224⟩,
  ⟨3909243,4167122⟩,
  ⟨3909136,4167021⟩
]

theorem screenA230300Block04480_04512 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04480 screenA230300Boundary04512 screenA230300Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4480 screenA230300Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04512_04544 : List CellEndpoint := [
  ⟨3909029,4166920⟩,
  ⟨3908922,4166819⟩,
  ⟨3908815,4166718⟩,
  ⟨3908708,4166617⟩,
  ⟨3908601,4166516⟩,
  ⟨3908494,4166415⟩,
  ⟨3908387,4166314⟩,
  ⟨3908280,4166213⟩,
  ⟨3908173,4166112⟩,
  ⟨3908066,4166011⟩,
  ⟨3907959,4165910⟩,
  ⟨3907852,4165810⟩,
  ⟨3907745,4165709⟩,
  ⟨3907638,4165608⟩,
  ⟨3907532,4165507⟩,
  ⟨3907425,4165406⟩,
  ⟨3907318,4165305⟩,
  ⟨3907211,4165205⟩,
  ⟨3907105,4165104⟩,
  ⟨3906998,4165003⟩,
  ⟨3906891,4164903⟩,
  ⟨3906785,4164802⟩,
  ⟨3906678,4164701⟩,
  ⟨3906571,4164601⟩,
  ⟨3906465,4164500⟩,
  ⟨3906358,4164399⟩,
  ⟨3906252,4164299⟩,
  ⟨3906145,4164198⟩,
  ⟨3906039,4164098⟩,
  ⟨3905932,4163997⟩,
  ⟨3905826,4163897⟩,
  ⟨3905719,4163796⟩
]

theorem screenA230300Block04512_04544 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04512 screenA230300Boundary04544 screenA230300Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4512 screenA230300Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04544_04576 : List CellEndpoint := [
  ⟨3905613,4163696⟩,
  ⟨3905506,4163595⟩,
  ⟨3905400,4163495⟩,
  ⟨3905294,4163395⟩,
  ⟨3905187,4163294⟩,
  ⟨3905081,4163194⟩,
  ⟨3904975,4163093⟩,
  ⟨3904868,4162993⟩,
  ⟨3904762,4162893⟩,
  ⟨3904656,4162793⟩,
  ⟨3904550,4162692⟩,
  ⟨3904443,4162592⟩,
  ⟨3904337,4162492⟩,
  ⟨3904231,4162392⟩,
  ⟨3904125,4162291⟩,
  ⟨3904019,4162191⟩,
  ⟨3903913,4162091⟩,
  ⟨3903807,4161991⟩,
  ⟨3903701,4161891⟩,
  ⟨3903595,4161791⟩,
  ⟨3903489,4161691⟩,
  ⟨3903383,4161591⟩,
  ⟨3903277,4161491⟩,
  ⟨3903171,4161391⟩,
  ⟨3903065,4161291⟩,
  ⟨3902959,4161191⟩,
  ⟨3902853,4161091⟩,
  ⟨3902747,4160991⟩,
  ⟨3902641,4160891⟩,
  ⟨3902535,4160791⟩,
  ⟨3902430,4160691⟩,
  ⟨3902324,4160591⟩
]

theorem screenA230300Block04544_04576 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04544 screenA230300Boundary04576 screenA230300Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4544 screenA230300Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04576_04608 : List CellEndpoint := [
  ⟨3902218,4160492⟩,
  ⟨3902112,4160392⟩,
  ⟨3902007,4160292⟩,
  ⟨3901901,4160192⟩,
  ⟨3901795,4160093⟩,
  ⟨3901690,4159993⟩,
  ⟨3901584,4159893⟩,
  ⟨3901478,4159793⟩,
  ⟨3901373,4159694⟩,
  ⟨3901267,4159594⟩,
  ⟨3901162,4159495⟩,
  ⟨3901056,4159395⟩,
  ⟨3900950,4159295⟩,
  ⟨3900845,4159196⟩,
  ⟨3900740,4159096⟩,
  ⟨3900634,4158997⟩,
  ⟨3900529,4158897⟩,
  ⟨3900423,4158798⟩,
  ⟨3900318,4158698⟩,
  ⟨3900212,4158599⟩,
  ⟨3900107,4158499⟩,
  ⟨3900002,4158400⟩,
  ⟨3899896,4158301⟩,
  ⟨3899791,4158201⟩,
  ⟨3899686,4158102⟩,
  ⟨3899581,4158002⟩,
  ⟨3899475,4157903⟩,
  ⟨3899370,4157804⟩,
  ⟨3899265,4157705⟩,
  ⟨3899160,4157605⟩,
  ⟨3899055,4157506⟩,
  ⟨3898950,4157407⟩
]

theorem screenA230300Block04576_04608 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04576 screenA230300Boundary04608 screenA230300Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4576 screenA230300Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04096_04160 : List CellEndpoint := screenA230300Rows04096_04128++screenA230300Rows04128_04160
theorem screenA230300Block04096_04160 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04096 screenA230300Boundary04160 screenA230300Rows04096_04160 :=
  screenA230300Block04096_04128.append screenA230300Block04128_04160

def screenA230300Rows04160_04224 : List CellEndpoint := screenA230300Rows04160_04192++screenA230300Rows04192_04224
theorem screenA230300Block04160_04224 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04160 screenA230300Boundary04224 screenA230300Rows04160_04224 :=
  screenA230300Block04160_04192.append screenA230300Block04192_04224

def screenA230300Rows04096_04224 : List CellEndpoint := screenA230300Rows04096_04160++screenA230300Rows04160_04224
theorem screenA230300Block04096_04224 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04096 screenA230300Boundary04224 screenA230300Rows04096_04224 :=
  screenA230300Block04096_04160.append screenA230300Block04160_04224

def screenA230300Rows04224_04288 : List CellEndpoint := screenA230300Rows04224_04256++screenA230300Rows04256_04288
theorem screenA230300Block04224_04288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04224 screenA230300Boundary04288 screenA230300Rows04224_04288 :=
  screenA230300Block04224_04256.append screenA230300Block04256_04288

def screenA230300Rows04288_04352 : List CellEndpoint := screenA230300Rows04288_04320++screenA230300Rows04320_04352
theorem screenA230300Block04288_04352 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04288 screenA230300Boundary04352 screenA230300Rows04288_04352 :=
  screenA230300Block04288_04320.append screenA230300Block04320_04352

def screenA230300Rows04224_04352 : List CellEndpoint := screenA230300Rows04224_04288++screenA230300Rows04288_04352
theorem screenA230300Block04224_04352 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04224 screenA230300Boundary04352 screenA230300Rows04224_04352 :=
  screenA230300Block04224_04288.append screenA230300Block04288_04352

def screenA230300Rows04096_04352 : List CellEndpoint := screenA230300Rows04096_04224++screenA230300Rows04224_04352
theorem screenA230300Block04096_04352 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04096 screenA230300Boundary04352 screenA230300Rows04096_04352 :=
  screenA230300Block04096_04224.append screenA230300Block04224_04352

def screenA230300Rows04352_04416 : List CellEndpoint := screenA230300Rows04352_04384++screenA230300Rows04384_04416
theorem screenA230300Block04352_04416 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04352 screenA230300Boundary04416 screenA230300Rows04352_04416 :=
  screenA230300Block04352_04384.append screenA230300Block04384_04416

def screenA230300Rows04416_04480 : List CellEndpoint := screenA230300Rows04416_04448++screenA230300Rows04448_04480
theorem screenA230300Block04416_04480 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04416 screenA230300Boundary04480 screenA230300Rows04416_04480 :=
  screenA230300Block04416_04448.append screenA230300Block04448_04480

def screenA230300Rows04352_04480 : List CellEndpoint := screenA230300Rows04352_04416++screenA230300Rows04416_04480
theorem screenA230300Block04352_04480 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04352 screenA230300Boundary04480 screenA230300Rows04352_04480 :=
  screenA230300Block04352_04416.append screenA230300Block04416_04480

def screenA230300Rows04480_04544 : List CellEndpoint := screenA230300Rows04480_04512++screenA230300Rows04512_04544
theorem screenA230300Block04480_04544 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04480 screenA230300Boundary04544 screenA230300Rows04480_04544 :=
  screenA230300Block04480_04512.append screenA230300Block04512_04544

def screenA230300Rows04544_04608 : List CellEndpoint := screenA230300Rows04544_04576++screenA230300Rows04576_04608
theorem screenA230300Block04544_04608 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04544 screenA230300Boundary04608 screenA230300Rows04544_04608 :=
  screenA230300Block04544_04576.append screenA230300Block04576_04608

def screenA230300Rows04480_04608 : List CellEndpoint := screenA230300Rows04480_04544++screenA230300Rows04544_04608
theorem screenA230300Block04480_04608 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04480 screenA230300Boundary04608 screenA230300Rows04480_04608 :=
  screenA230300Block04480_04544.append screenA230300Block04544_04608

def screenA230300Rows04352_04608 : List CellEndpoint := screenA230300Rows04352_04480++screenA230300Rows04480_04608
theorem screenA230300Block04352_04608 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04352 screenA230300Boundary04608 screenA230300Rows04352_04608 :=
  screenA230300Block04352_04480.append screenA230300Block04480_04608

def screenA230300Rows04096_04608 : List CellEndpoint := screenA230300Rows04096_04352++screenA230300Rows04352_04608
theorem screenA230300Block04096_04608 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04096 screenA230300Boundary04608 screenA230300Rows04096_04608 :=
  screenA230300Block04096_04352.append screenA230300Block04352_04608

end V8.RealModel.ScreenGrid
