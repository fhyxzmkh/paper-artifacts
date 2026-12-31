import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows07168_07200 : List CellEndpoint := [
  ⟨3605837,3882220⟩,
  ⟨3605764,3882153⟩,
  ⟨3605691,3882085⟩,
  ⟨3605618,3882017⟩,
  ⟨3605546,3881949⟩,
  ⟨3605473,3881881⟩,
  ⟨3605400,3881814⟩,
  ⟨3605327,3881746⟩,
  ⟨3605255,3881678⟩,
  ⟨3605182,3881610⟩,
  ⟨3605109,3881543⟩,
  ⟨3605037,3881475⟩,
  ⟨3604964,3881407⟩,
  ⟨3604891,3881339⟩,
  ⟨3604818,3881272⟩,
  ⟨3604746,3881204⟩,
  ⟨3604673,3881136⟩,
  ⟨3604601,3881069⟩,
  ⟨3604528,3881001⟩,
  ⟨3604455,3880933⟩,
  ⟨3604383,3880866⟩,
  ⟨3604310,3880798⟩,
  ⟨3604237,3880730⟩,
  ⟨3604165,3880663⟩,
  ⟨3604092,3880595⟩,
  ⟨3604020,3880527⟩,
  ⟨3603947,3880460⟩,
  ⟨3603875,3880392⟩,
  ⟨3603802,3880325⟩,
  ⟨3603729,3880257⟩,
  ⟨3603657,3880189⟩,
  ⟨3603584,3880122⟩
]

theorem screenA175400Block07168_07200 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07168 screenA175400Boundary07200 screenA175400Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7168 screenA175400Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07200_07232 : List CellEndpoint := [
  ⟨3603512,3880054⟩,
  ⟨3603439,3879987⟩,
  ⟨3603367,3879919⟩,
  ⟨3603294,3879852⟩,
  ⟨3603222,3879784⟩,
  ⟨3603149,3879716⟩,
  ⟨3603077,3879649⟩,
  ⟨3603005,3879581⟩,
  ⟨3602932,3879514⟩,
  ⟨3602860,3879446⟩,
  ⟨3602787,3879379⟩,
  ⟨3602715,3879312⟩,
  ⟨3602642,3879244⟩,
  ⟨3602570,3879177⟩,
  ⟨3602498,3879109⟩,
  ⟨3602425,3879042⟩,
  ⟨3602353,3878974⟩,
  ⟨3602280,3878907⟩,
  ⟨3602208,3878839⟩,
  ⟨3602136,3878772⟩,
  ⟨3602063,3878705⟩,
  ⟨3601991,3878637⟩,
  ⟨3601919,3878570⟩,
  ⟨3601846,3878502⟩,
  ⟨3601774,3878435⟩,
  ⟨3601702,3878368⟩,
  ⟨3601629,3878300⟩,
  ⟨3601557,3878233⟩,
  ⟨3601485,3878166⟩,
  ⟨3601413,3878098⟩,
  ⟨3601340,3878031⟩,
  ⟨3601268,3877964⟩
]

theorem screenA175400Block07200_07232 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07200 screenA175400Boundary07232 screenA175400Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7200 screenA175400Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07232_07264 : List CellEndpoint := [
  ⟨3601196,3877896⟩,
  ⟨3601124,3877829⟩,
  ⟨3601051,3877762⟩,
  ⟨3600979,3877695⟩,
  ⟨3600907,3877627⟩,
  ⟨3600835,3877560⟩,
  ⟨3600763,3877493⟩,
  ⟨3600690,3877426⟩,
  ⟨3600618,3877358⟩,
  ⟨3600546,3877291⟩,
  ⟨3600474,3877224⟩,
  ⟨3600402,3877157⟩,
  ⟨3600330,3877089⟩,
  ⟨3600257,3877022⟩,
  ⟨3600185,3876955⟩,
  ⟨3600113,3876888⟩,
  ⟨3600041,3876821⟩,
  ⟨3599969,3876754⟩,
  ⟨3599897,3876686⟩,
  ⟨3599825,3876619⟩,
  ⟨3599753,3876552⟩,
  ⟨3599681,3876485⟩,
  ⟨3599609,3876418⟩,
  ⟨3599536,3876351⟩,
  ⟨3599464,3876284⟩,
  ⟨3599392,3876217⟩,
  ⟨3599320,3876149⟩,
  ⟨3599248,3876082⟩,
  ⟨3599176,3876015⟩,
  ⟨3599104,3875948⟩,
  ⟨3599032,3875881⟩,
  ⟨3598960,3875814⟩
]

theorem screenA175400Block07232_07264 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07232 screenA175400Boundary07264 screenA175400Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7232 screenA175400Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07264_07296 : List CellEndpoint := [
  ⟨3598888,3875747⟩,
  ⟨3598816,3875680⟩,
  ⟨3598744,3875613⟩,
  ⟨3598673,3875546⟩,
  ⟨3598601,3875479⟩,
  ⟨3598529,3875412⟩,
  ⟨3598457,3875345⟩,
  ⟨3598385,3875278⟩,
  ⟨3598313,3875211⟩,
  ⟨3598241,3875144⟩,
  ⟨3598169,3875077⟩,
  ⟨3598097,3875010⟩,
  ⟨3598025,3874943⟩,
  ⟨3597953,3874876⟩,
  ⟨3597882,3874809⟩,
  ⟨3597810,3874743⟩,
  ⟨3597738,3874676⟩,
  ⟨3597666,3874609⟩,
  ⟨3597594,3874542⟩,
  ⟨3597522,3874475⟩,
  ⟨3597451,3874408⟩,
  ⟨3597379,3874341⟩,
  ⟨3597307,3874274⟩,
  ⟨3597235,3874207⟩,
  ⟨3597163,3874141⟩,
  ⟨3597092,3874074⟩,
  ⟨3597020,3874007⟩,
  ⟨3596948,3873940⟩,
  ⟨3596876,3873873⟩,
  ⟨3596805,3873807⟩,
  ⟨3596733,3873740⟩,
  ⟨3596661,3873673⟩
]

theorem screenA175400Block07264_07296 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07264 screenA175400Boundary07296 screenA175400Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7264 screenA175400Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07296_07328 : List CellEndpoint := [
  ⟨3596590,3873606⟩,
  ⟨3596518,3873539⟩,
  ⟨3596446,3873473⟩,
  ⟨3596374,3873406⟩,
  ⟨3596303,3873339⟩,
  ⟨3596231,3873272⟩,
  ⟨3596159,3873206⟩,
  ⟨3596088,3873139⟩,
  ⟨3596016,3873072⟩,
  ⟨3595945,3873006⟩,
  ⟨3595873,3872939⟩,
  ⟨3595801,3872872⟩,
  ⟨3595730,3872806⟩,
  ⟨3595658,3872739⟩,
  ⟨3595587,3872672⟩,
  ⟨3595515,3872606⟩,
  ⟨3595443,3872539⟩,
  ⟨3595372,3872472⟩,
  ⟨3595300,3872406⟩,
  ⟨3595229,3872339⟩,
  ⟨3595157,3872272⟩,
  ⟨3595086,3872206⟩,
  ⟨3595014,3872139⟩,
  ⟨3594943,3872073⟩,
  ⟨3594871,3872006⟩,
  ⟨3594800,3871939⟩,
  ⟨3594728,3871873⟩,
  ⟨3594657,3871806⟩,
  ⟨3594585,3871740⟩,
  ⟨3594514,3871673⟩,
  ⟨3594442,3871607⟩,
  ⟨3594371,3871540⟩
]

theorem screenA175400Block07296_07328 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07296 screenA175400Boundary07328 screenA175400Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7296 screenA175400Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07328_07360 : List CellEndpoint := [
  ⟨3594299,3871474⟩,
  ⟨3594228,3871407⟩,
  ⟨3594156,3871341⟩,
  ⟨3594085,3871274⟩,
  ⟨3594014,3871208⟩,
  ⟨3593942,3871141⟩,
  ⟨3593871,3871075⟩,
  ⟨3593799,3871008⟩,
  ⟨3593728,3870942⟩,
  ⟨3593657,3870875⟩,
  ⟨3593585,3870809⟩,
  ⟨3593514,3870742⟩,
  ⟨3593443,3870676⟩,
  ⟨3593371,3870610⟩,
  ⟨3593300,3870543⟩,
  ⟨3593229,3870477⟩,
  ⟨3593157,3870410⟩,
  ⟨3593086,3870344⟩,
  ⟨3593015,3870278⟩,
  ⟨3592943,3870211⟩,
  ⟨3592872,3870145⟩,
  ⟨3592801,3870079⟩,
  ⟨3592730,3870012⟩,
  ⟨3592658,3869946⟩,
  ⟨3592587,3869880⟩,
  ⟨3592516,3869813⟩,
  ⟨3592445,3869747⟩,
  ⟨3592373,3869681⟩,
  ⟨3592302,3869614⟩,
  ⟨3592231,3869548⟩,
  ⟨3592160,3869482⟩,
  ⟨3592089,3869415⟩
]

theorem screenA175400Block07328_07360 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07328 screenA175400Boundary07360 screenA175400Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7328 screenA175400Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07360_07392 : List CellEndpoint := [
  ⟨3592017,3869349⟩,
  ⟨3591946,3869283⟩,
  ⟨3591875,3869217⟩,
  ⟨3591804,3869150⟩,
  ⟨3591733,3869084⟩,
  ⟨3591662,3869018⟩,
  ⟨3591591,3868952⟩,
  ⟨3591519,3868886⟩,
  ⟨3591448,3868819⟩,
  ⟨3591377,3868753⟩,
  ⟨3591306,3868687⟩,
  ⟨3591235,3868621⟩,
  ⟨3591164,3868555⟩,
  ⟨3591093,3868489⟩,
  ⟨3591022,3868422⟩,
  ⟨3590951,3868356⟩,
  ⟨3590880,3868290⟩,
  ⟨3590809,3868224⟩,
  ⟨3590738,3868158⟩,
  ⟨3590666,3868092⟩,
  ⟨3590595,3868026⟩,
  ⟨3590524,3867960⟩,
  ⟨3590453,3867893⟩,
  ⟨3590382,3867827⟩,
  ⟨3590311,3867761⟩,
  ⟨3590240,3867695⟩,
  ⟨3590170,3867629⟩,
  ⟨3590099,3867563⟩,
  ⟨3590028,3867497⟩,
  ⟨3589957,3867431⟩,
  ⟨3589886,3867365⟩,
  ⟨3589815,3867299⟩
]

theorem screenA175400Block07360_07392 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07360 screenA175400Boundary07392 screenA175400Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7360 screenA175400Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07392_07424 : List CellEndpoint := [
  ⟨3589744,3867233⟩,
  ⟨3589673,3867167⟩,
  ⟨3589602,3867101⟩,
  ⟨3589531,3867035⟩,
  ⟨3589460,3866969⟩,
  ⟨3589389,3866903⟩,
  ⟨3589318,3866837⟩,
  ⟨3589248,3866771⟩,
  ⟨3589177,3866705⟩,
  ⟨3589106,3866639⟩,
  ⟨3589035,3866573⟩,
  ⟨3588964,3866507⟩,
  ⟨3588893,3866442⟩,
  ⟨3588823,3866376⟩,
  ⟨3588752,3866310⟩,
  ⟨3588681,3866244⟩,
  ⟨3588610,3866178⟩,
  ⟨3588539,3866112⟩,
  ⟨3588469,3866046⟩,
  ⟨3588398,3865980⟩,
  ⟨3588327,3865915⟩,
  ⟨3588256,3865849⟩,
  ⟨3588186,3865783⟩,
  ⟨3588115,3865717⟩,
  ⟨3588044,3865651⟩,
  ⟨3587973,3865585⟩,
  ⟨3587903,3865520⟩,
  ⟨3587832,3865454⟩,
  ⟨3587761,3865388⟩,
  ⟨3587691,3865322⟩,
  ⟨3587620,3865256⟩,
  ⟨3587549,3865191⟩
]

theorem screenA175400Block07392_07424 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07392 screenA175400Boundary07424 screenA175400Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7392 screenA175400Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07424_07456 : List CellEndpoint := [
  ⟨3587479,3865125⟩,
  ⟨3587408,3865059⟩,
  ⟨3587337,3864993⟩,
  ⟨3587267,3864928⟩,
  ⟨3587196,3864862⟩,
  ⟨3587125,3864796⟩,
  ⟨3587055,3864731⟩,
  ⟨3586984,3864665⟩,
  ⟨3586914,3864599⟩,
  ⟨3586843,3864534⟩,
  ⟨3586772,3864468⟩,
  ⟨3586702,3864402⟩,
  ⟨3586631,3864337⟩,
  ⟨3586561,3864271⟩,
  ⟨3586490,3864205⟩,
  ⟨3586420,3864140⟩,
  ⟨3586349,3864074⟩,
  ⟨3586279,3864008⟩,
  ⟨3586208,3863943⟩,
  ⟨3586138,3863877⟩,
  ⟨3586067,3863811⟩,
  ⟨3585997,3863746⟩,
  ⟨3585926,3863680⟩,
  ⟨3585856,3863615⟩,
  ⟨3585785,3863549⟩,
  ⟨3585715,3863484⟩,
  ⟨3585644,3863418⟩,
  ⟨3585574,3863353⟩,
  ⟨3585503,3863287⟩,
  ⟨3585433,3863221⟩,
  ⟨3585363,3863156⟩,
  ⟨3585292,3863090⟩
]

theorem screenA175400Block07424_07456 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07424 screenA175400Boundary07456 screenA175400Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7424 screenA175400Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07456_07488 : List CellEndpoint := [
  ⟨3585222,3863025⟩,
  ⟨3585151,3862959⟩,
  ⟨3585081,3862894⟩,
  ⟨3585011,3862828⟩,
  ⟨3584940,3862763⟩,
  ⟨3584870,3862698⟩,
  ⟨3584799,3862632⟩,
  ⟨3584729,3862567⟩,
  ⟨3584659,3862501⟩,
  ⟨3584588,3862436⟩,
  ⟨3584518,3862370⟩,
  ⟨3584448,3862305⟩,
  ⟨3584378,3862239⟩,
  ⟨3584307,3862174⟩,
  ⟨3584237,3862109⟩,
  ⟨3584167,3862043⟩,
  ⟨3584096,3861978⟩,
  ⟨3584026,3861913⟩,
  ⟨3583956,3861847⟩,
  ⟨3583886,3861782⟩,
  ⟨3583815,3861716⟩,
  ⟨3583745,3861651⟩,
  ⟨3583675,3861586⟩,
  ⟨3583605,3861520⟩,
  ⟨3583534,3861455⟩,
  ⟨3583464,3861390⟩,
  ⟨3583394,3861325⟩,
  ⟨3583324,3861259⟩,
  ⟨3583254,3861194⟩,
  ⟨3583183,3861129⟩,
  ⟨3583113,3861063⟩,
  ⟨3583043,3860998⟩
]

theorem screenA175400Block07456_07488 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07456 screenA175400Boundary07488 screenA175400Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7456 screenA175400Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07488_07520 : List CellEndpoint := [
  ⟨3582973,3860933⟩,
  ⟨3582903,3860868⟩,
  ⟨3582833,3860802⟩,
  ⟨3582762,3860737⟩,
  ⟨3582692,3860672⟩,
  ⟨3582622,3860607⟩,
  ⟨3582552,3860541⟩,
  ⟨3582482,3860476⟩,
  ⟨3582412,3860411⟩,
  ⟨3582342,3860346⟩,
  ⟨3582272,3860281⟩,
  ⟨3582202,3860216⟩,
  ⟨3582132,3860150⟩,
  ⟨3582062,3860085⟩,
  ⟨3581992,3860020⟩,
  ⟨3581922,3859955⟩,
  ⟨3581851,3859890⟩,
  ⟨3581781,3859825⟩,
  ⟨3581711,3859760⟩,
  ⟨3581641,3859694⟩,
  ⟨3581571,3859629⟩,
  ⟨3581501,3859564⟩,
  ⟨3581431,3859499⟩,
  ⟨3581361,3859434⟩,
  ⟨3581292,3859369⟩,
  ⟨3581222,3859304⟩,
  ⟨3581152,3859239⟩,
  ⟨3581082,3859174⟩,
  ⟨3581012,3859109⟩,
  ⟨3580942,3859044⟩,
  ⟨3580872,3858979⟩,
  ⟨3580802,3858914⟩
]

theorem screenA175400Block07488_07520 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07488 screenA175400Boundary07520 screenA175400Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7488 screenA175400Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07520_07552 : List CellEndpoint := [
  ⟨3580732,3858849⟩,
  ⟨3580662,3858784⟩,
  ⟨3580592,3858719⟩,
  ⟨3580522,3858654⟩,
  ⟨3580453,3858589⟩,
  ⟨3580383,3858524⟩,
  ⟨3580313,3858459⟩,
  ⟨3580243,3858394⟩,
  ⟨3580173,3858329⟩,
  ⟨3580103,3858264⟩,
  ⟨3580034,3858199⟩,
  ⟨3579964,3858134⟩,
  ⟨3579894,3858069⟩,
  ⟨3579824,3858004⟩,
  ⟨3579754,3857939⟩,
  ⟨3579684,3857874⟩,
  ⟨3579615,3857810⟩,
  ⟨3579545,3857745⟩,
  ⟨3579475,3857680⟩,
  ⟨3579405,3857615⟩,
  ⟨3579336,3857550⟩,
  ⟨3579266,3857485⟩,
  ⟨3579196,3857420⟩,
  ⟨3579126,3857356⟩,
  ⟨3579057,3857291⟩,
  ⟨3578987,3857226⟩,
  ⟨3578917,3857161⟩,
  ⟨3578848,3857096⟩,
  ⟨3578778,3857032⟩,
  ⟨3578708,3856967⟩,
  ⟨3578639,3856902⟩,
  ⟨3578569,3856837⟩
]

theorem screenA175400Block07520_07552 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07520 screenA175400Boundary07552 screenA175400Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7520 screenA175400Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07552_07584 : List CellEndpoint := [
  ⟨3578499,3856772⟩,
  ⟨3578430,3856708⟩,
  ⟨3578360,3856643⟩,
  ⟨3578290,3856578⟩,
  ⟨3578221,3856513⟩,
  ⟨3578151,3856449⟩,
  ⟨3578082,3856384⟩,
  ⟨3578012,3856319⟩,
  ⟨3577942,3856255⟩,
  ⟨3577873,3856190⟩,
  ⟨3577803,3856125⟩,
  ⟨3577734,3856060⟩,
  ⟨3577664,3855996⟩,
  ⟨3577595,3855931⟩,
  ⟨3577525,3855866⟩,
  ⟨3577456,3855802⟩,
  ⟨3577386,3855737⟩,
  ⟨3577316,3855673⟩,
  ⟨3577247,3855608⟩,
  ⟨3577177,3855543⟩,
  ⟨3577108,3855479⟩,
  ⟨3577038,3855414⟩,
  ⟨3576969,3855349⟩,
  ⟨3576899,3855285⟩,
  ⟨3576830,3855220⟩,
  ⟨3576761,3855156⟩,
  ⟨3576691,3855091⟩,
  ⟨3576622,3855027⟩,
  ⟨3576552,3854962⟩,
  ⟨3576483,3854897⟩,
  ⟨3576413,3854833⟩,
  ⟨3576344,3854768⟩
]

theorem screenA175400Block07552_07584 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07552 screenA175400Boundary07584 screenA175400Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7552 screenA175400Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07584_07616 : List CellEndpoint := [
  ⟨3576275,3854704⟩,
  ⟨3576205,3854639⟩,
  ⟨3576136,3854575⟩,
  ⟨3576066,3854510⟩,
  ⟨3575997,3854446⟩,
  ⟨3575928,3854381⟩,
  ⟨3575858,3854317⟩,
  ⟨3575789,3854252⟩,
  ⟨3575720,3854188⟩,
  ⟨3575650,3854123⟩,
  ⟨3575581,3854059⟩,
  ⟨3575512,3853995⟩,
  ⟨3575442,3853930⟩,
  ⟨3575373,3853866⟩,
  ⟨3575304,3853801⟩,
  ⟨3575234,3853737⟩,
  ⟨3575165,3853673⟩,
  ⟨3575096,3853608⟩,
  ⟨3575027,3853544⟩,
  ⟨3574957,3853479⟩,
  ⟨3574888,3853415⟩,
  ⟨3574819,3853351⟩,
  ⟨3574750,3853286⟩,
  ⟨3574680,3853222⟩,
  ⟨3574611,3853158⟩,
  ⟨3574542,3853093⟩,
  ⟨3574473,3853029⟩,
  ⟨3574404,3852965⟩,
  ⟨3574334,3852900⟩,
  ⟨3574265,3852836⟩,
  ⟨3574196,3852772⟩,
  ⟨3574127,3852707⟩
]

theorem screenA175400Block07584_07616 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07584 screenA175400Boundary07616 screenA175400Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7584 screenA175400Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07616_07648 : List CellEndpoint := [
  ⟨3574058,3852643⟩,
  ⟨3573989,3852579⟩,
  ⟨3573919,3852515⟩,
  ⟨3573850,3852450⟩,
  ⟨3573781,3852386⟩,
  ⟨3573712,3852322⟩,
  ⟨3573643,3852258⟩,
  ⟨3573574,3852193⟩,
  ⟨3573505,3852129⟩,
  ⟨3573436,3852065⟩,
  ⟨3573367,3852001⟩,
  ⟨3573297,3851936⟩,
  ⟨3573228,3851872⟩,
  ⟨3573159,3851808⟩,
  ⟨3573090,3851744⟩,
  ⟨3573021,3851680⟩,
  ⟨3572952,3851616⟩,
  ⟨3572883,3851551⟩,
  ⟨3572814,3851487⟩,
  ⟨3572745,3851423⟩,
  ⟨3572676,3851359⟩,
  ⟨3572607,3851295⟩,
  ⟨3572538,3851231⟩,
  ⟨3572469,3851167⟩,
  ⟨3572400,3851103⟩,
  ⟨3572331,3851038⟩,
  ⟨3572262,3850974⟩,
  ⟨3572193,3850910⟩,
  ⟨3572124,3850846⟩,
  ⟨3572055,3850782⟩,
  ⟨3571986,3850718⟩,
  ⟨3571918,3850654⟩
]

theorem screenA175400Block07616_07648 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07616 screenA175400Boundary07648 screenA175400Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7616 screenA175400Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07648_07680 : List CellEndpoint := [
  ⟨3571849,3850590⟩,
  ⟨3571780,3850526⟩,
  ⟨3571711,3850462⟩,
  ⟨3571642,3850398⟩,
  ⟨3571573,3850334⟩,
  ⟨3571504,3850270⟩,
  ⟨3571435,3850206⟩,
  ⟨3571366,3850142⟩,
  ⟨3571298,3850078⟩,
  ⟨3571229,3850014⟩,
  ⟨3571160,3849950⟩,
  ⟨3571091,3849886⟩,
  ⟨3571022,3849822⟩,
  ⟨3570953,3849758⟩,
  ⟨3570885,3849694⟩,
  ⟨3570816,3849630⟩,
  ⟨3570747,3849566⟩,
  ⟨3570678,3849502⟩,
  ⟨3570609,3849438⟩,
  ⟨3570541,3849374⟩,
  ⟨3570472,3849311⟩,
  ⟨3570403,3849247⟩,
  ⟨3570334,3849183⟩,
  ⟨3570266,3849119⟩,
  ⟨3570197,3849055⟩,
  ⟨3570128,3848991⟩,
  ⟨3570059,3848927⟩,
  ⟨3569991,3848864⟩,
  ⟨3569922,3848800⟩,
  ⟨3569853,3848736⟩,
  ⟨3569785,3848672⟩,
  ⟨3569716,3848608⟩
]

theorem screenA175400Block07648_07680 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07648 screenA175400Boundary07680 screenA175400Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7648 screenA175400Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07168_07232 : List CellEndpoint := screenA175400Rows07168_07200++screenA175400Rows07200_07232
theorem screenA175400Block07168_07232 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07168 screenA175400Boundary07232 screenA175400Rows07168_07232 :=
  screenA175400Block07168_07200.append screenA175400Block07200_07232

def screenA175400Rows07232_07296 : List CellEndpoint := screenA175400Rows07232_07264++screenA175400Rows07264_07296
theorem screenA175400Block07232_07296 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07232 screenA175400Boundary07296 screenA175400Rows07232_07296 :=
  screenA175400Block07232_07264.append screenA175400Block07264_07296

def screenA175400Rows07168_07296 : List CellEndpoint := screenA175400Rows07168_07232++screenA175400Rows07232_07296
theorem screenA175400Block07168_07296 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07168 screenA175400Boundary07296 screenA175400Rows07168_07296 :=
  screenA175400Block07168_07232.append screenA175400Block07232_07296

def screenA175400Rows07296_07360 : List CellEndpoint := screenA175400Rows07296_07328++screenA175400Rows07328_07360
theorem screenA175400Block07296_07360 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07296 screenA175400Boundary07360 screenA175400Rows07296_07360 :=
  screenA175400Block07296_07328.append screenA175400Block07328_07360

def screenA175400Rows07360_07424 : List CellEndpoint := screenA175400Rows07360_07392++screenA175400Rows07392_07424
theorem screenA175400Block07360_07424 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07360 screenA175400Boundary07424 screenA175400Rows07360_07424 :=
  screenA175400Block07360_07392.append screenA175400Block07392_07424

def screenA175400Rows07296_07424 : List CellEndpoint := screenA175400Rows07296_07360++screenA175400Rows07360_07424
theorem screenA175400Block07296_07424 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07296 screenA175400Boundary07424 screenA175400Rows07296_07424 :=
  screenA175400Block07296_07360.append screenA175400Block07360_07424

def screenA175400Rows07168_07424 : List CellEndpoint := screenA175400Rows07168_07296++screenA175400Rows07296_07424
theorem screenA175400Block07168_07424 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07168 screenA175400Boundary07424 screenA175400Rows07168_07424 :=
  screenA175400Block07168_07296.append screenA175400Block07296_07424

def screenA175400Rows07424_07488 : List CellEndpoint := screenA175400Rows07424_07456++screenA175400Rows07456_07488
theorem screenA175400Block07424_07488 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07424 screenA175400Boundary07488 screenA175400Rows07424_07488 :=
  screenA175400Block07424_07456.append screenA175400Block07456_07488

def screenA175400Rows07488_07552 : List CellEndpoint := screenA175400Rows07488_07520++screenA175400Rows07520_07552
theorem screenA175400Block07488_07552 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07488 screenA175400Boundary07552 screenA175400Rows07488_07552 :=
  screenA175400Block07488_07520.append screenA175400Block07520_07552

def screenA175400Rows07424_07552 : List CellEndpoint := screenA175400Rows07424_07488++screenA175400Rows07488_07552
theorem screenA175400Block07424_07552 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07424 screenA175400Boundary07552 screenA175400Rows07424_07552 :=
  screenA175400Block07424_07488.append screenA175400Block07488_07552

def screenA175400Rows07552_07616 : List CellEndpoint := screenA175400Rows07552_07584++screenA175400Rows07584_07616
theorem screenA175400Block07552_07616 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07552 screenA175400Boundary07616 screenA175400Rows07552_07616 :=
  screenA175400Block07552_07584.append screenA175400Block07584_07616

def screenA175400Rows07616_07680 : List CellEndpoint := screenA175400Rows07616_07648++screenA175400Rows07648_07680
theorem screenA175400Block07616_07680 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07616 screenA175400Boundary07680 screenA175400Rows07616_07680 :=
  screenA175400Block07616_07648.append screenA175400Block07648_07680

def screenA175400Rows07552_07680 : List CellEndpoint := screenA175400Rows07552_07616++screenA175400Rows07616_07680
theorem screenA175400Block07552_07680 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07552 screenA175400Boundary07680 screenA175400Rows07552_07680 :=
  screenA175400Block07552_07616.append screenA175400Block07616_07680

def screenA175400Rows07424_07680 : List CellEndpoint := screenA175400Rows07424_07552++screenA175400Rows07552_07680
theorem screenA175400Block07424_07680 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07424 screenA175400Boundary07680 screenA175400Rows07424_07680 :=
  screenA175400Block07424_07552.append screenA175400Block07552_07680

def screenA175400Rows07168_07680 : List CellEndpoint := screenA175400Rows07168_07424++screenA175400Rows07424_07680
theorem screenA175400Block07168_07680 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07168 screenA175400Boundary07680 screenA175400Rows07168_07680 :=
  screenA175400Block07168_07424.append screenA175400Block07424_07680

end V8.RealModel.ScreenGrid
