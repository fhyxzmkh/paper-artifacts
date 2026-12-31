import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows09728_09760 : List CellEndpoint := [
  ⟨3316834,3614831⟩,
  ⟨3316775,3614778⟩,
  ⟨3316717,3614725⟩,
  ⟨3316658,3614672⟩,
  ⟨3316600,3614618⟩,
  ⟨3316541,3614565⟩,
  ⟨3316482,3614512⟩,
  ⟨3316424,3614459⟩,
  ⟨3316365,3614406⟩,
  ⟨3316307,3614352⟩,
  ⟨3316248,3614299⟩,
  ⟨3316189,3614246⟩,
  ⟨3316131,3614193⟩,
  ⟨3316072,3614139⟩,
  ⟨3316014,3614086⟩,
  ⟨3315955,3614033⟩,
  ⟨3315897,3613980⟩,
  ⟨3315838,3613927⟩,
  ⟨3315780,3613873⟩,
  ⟨3315721,3613820⟩,
  ⟨3315663,3613767⟩,
  ⟨3315604,3613714⟩,
  ⟨3315546,3613661⟩,
  ⟨3315487,3613608⟩,
  ⟨3315429,3613554⟩,
  ⟨3315370,3613501⟩,
  ⟨3315312,3613448⟩,
  ⟨3315253,3613395⟩,
  ⟨3315195,3613342⟩,
  ⟨3315136,3613289⟩,
  ⟨3315078,3613236⟩,
  ⟨3315019,3613183⟩
]

theorem screenA114500Block09728_09760 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09728 screenA114500Boundary09760 screenA114500Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9728 screenA114500Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09760_09792 : List CellEndpoint := [
  ⟨3314961,3613129⟩,
  ⟨3314902,3613076⟩,
  ⟨3314844,3613023⟩,
  ⟨3314785,3612970⟩,
  ⟨3314727,3612917⟩,
  ⟨3314668,3612864⟩,
  ⟨3314610,3612811⟩,
  ⟨3314552,3612758⟩,
  ⟨3314493,3612705⟩,
  ⟨3314435,3612652⟩,
  ⟨3314376,3612599⟩,
  ⟨3314318,3612545⟩,
  ⟨3314259,3612492⟩,
  ⟨3314201,3612439⟩,
  ⟨3314143,3612386⟩,
  ⟨3314084,3612333⟩,
  ⟨3314026,3612280⟩,
  ⟨3313967,3612227⟩,
  ⟨3313909,3612174⟩,
  ⟨3313851,3612121⟩,
  ⟨3313792,3612068⟩,
  ⟨3313734,3612015⟩,
  ⟨3313676,3611962⟩,
  ⟨3313617,3611909⟩,
  ⟨3313559,3611856⟩,
  ⟨3313501,3611803⟩,
  ⟨3313442,3611750⟩,
  ⟨3313384,3611697⟩,
  ⟨3313326,3611644⟩,
  ⟨3313267,3611591⟩,
  ⟨3313209,3611538⟩,
  ⟨3313151,3611485⟩
]

theorem screenA114500Block09760_09792 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09760 screenA114500Boundary09792 screenA114500Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9760 screenA114500Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09792_09824 : List CellEndpoint := [
  ⟨3313092,3611432⟩,
  ⟨3313034,3611379⟩,
  ⟨3312976,3611326⟩,
  ⟨3312917,3611273⟩,
  ⟨3312859,3611220⟩,
  ⟨3312801,3611168⟩,
  ⟨3312742,3611115⟩,
  ⟨3312684,3611062⟩,
  ⟨3312626,3611009⟩,
  ⟨3312568,3610956⟩,
  ⟨3312509,3610903⟩,
  ⟨3312451,3610850⟩,
  ⟨3312393,3610797⟩,
  ⟨3312335,3610744⟩,
  ⟨3312276,3610691⟩,
  ⟨3312218,3610638⟩,
  ⟨3312160,3610586⟩,
  ⟨3312102,3610533⟩,
  ⟨3312043,3610480⟩,
  ⟨3311985,3610427⟩,
  ⟨3311927,3610374⟩,
  ⟨3311869,3610321⟩,
  ⟨3311811,3610268⟩,
  ⟨3311752,3610215⟩,
  ⟨3311694,3610163⟩,
  ⟨3311636,3610110⟩,
  ⟨3311578,3610057⟩,
  ⟨3311520,3610004⟩,
  ⟨3311461,3609951⟩,
  ⟨3311403,3609898⟩,
  ⟨3311345,3609846⟩,
  ⟨3311287,3609793⟩
]

theorem screenA114500Block09792_09824 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09792 screenA114500Boundary09824 screenA114500Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9792 screenA114500Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09824_09856 : List CellEndpoint := [
  ⟨3311229,3609740⟩,
  ⟨3311171,3609687⟩,
  ⟨3311112,3609634⟩,
  ⟨3311054,3609582⟩,
  ⟨3310996,3609529⟩,
  ⟨3310938,3609476⟩,
  ⟨3310880,3609423⟩,
  ⟨3310822,3609370⟩,
  ⟨3310763,3609318⟩,
  ⟨3310705,3609265⟩,
  ⟨3310647,3609212⟩,
  ⟨3310589,3609159⟩,
  ⟨3310531,3609107⟩,
  ⟨3310473,3609054⟩,
  ⟨3310415,3609001⟩,
  ⟨3310357,3608948⟩,
  ⟨3310299,3608896⟩,
  ⟨3310240,3608843⟩,
  ⟨3310182,3608790⟩,
  ⟨3310124,3608737⟩,
  ⟨3310066,3608685⟩,
  ⟨3310008,3608632⟩,
  ⟨3309950,3608579⟩,
  ⟨3309892,3608527⟩,
  ⟨3309834,3608474⟩,
  ⟨3309776,3608421⟩,
  ⟨3309718,3608368⟩,
  ⟨3309660,3608316⟩,
  ⟨3309602,3608263⟩,
  ⟨3309544,3608210⟩,
  ⟨3309486,3608158⟩,
  ⟨3309428,3608105⟩
]

theorem screenA114500Block09824_09856 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09824 screenA114500Boundary09856 screenA114500Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9824 screenA114500Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09856_09888 : List CellEndpoint := [
  ⟨3309370,3608052⟩,
  ⟨3309312,3608000⟩,
  ⟨3309254,3607947⟩,
  ⟨3309196,3607894⟩,
  ⟨3309138,3607842⟩,
  ⟨3309080,3607789⟩,
  ⟨3309022,3607737⟩,
  ⟨3308964,3607684⟩,
  ⟨3308906,3607631⟩,
  ⟨3308848,3607579⟩,
  ⟨3308790,3607526⟩,
  ⟨3308732,3607473⟩,
  ⟨3308674,3607421⟩,
  ⟨3308616,3607368⟩,
  ⟨3308558,3607316⟩,
  ⟨3308500,3607263⟩,
  ⟨3308442,3607210⟩,
  ⟨3308384,3607158⟩,
  ⟨3308326,3607105⟩,
  ⟨3308268,3607053⟩,
  ⟨3308210,3607000⟩,
  ⟨3308152,3606948⟩,
  ⟨3308094,3606895⟩,
  ⟨3308036,3606842⟩,
  ⟨3307978,3606790⟩,
  ⟨3307921,3606737⟩,
  ⟨3307863,3606685⟩,
  ⟨3307805,3606632⟩,
  ⟨3307747,3606580⟩,
  ⟨3307689,3606527⟩,
  ⟨3307631,3606475⟩,
  ⟨3307573,3606422⟩
]

theorem screenA114500Block09856_09888 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09856 screenA114500Boundary09888 screenA114500Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9856 screenA114500Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09888_09920 : List CellEndpoint := [
  ⟨3307515,3606370⟩,
  ⟨3307458,3606317⟩,
  ⟨3307400,3606265⟩,
  ⟨3307342,3606212⟩,
  ⟨3307284,3606160⟩,
  ⟨3307226,3606107⟩,
  ⟨3307168,3606055⟩,
  ⟨3307110,3606002⟩,
  ⟨3307053,3605950⟩,
  ⟨3306995,3605897⟩,
  ⟨3306937,3605845⟩,
  ⟨3306879,3605792⟩,
  ⟨3306821,3605740⟩,
  ⟨3306764,3605687⟩,
  ⟨3306706,3605635⟩,
  ⟨3306648,3605583⟩,
  ⟨3306590,3605530⟩,
  ⟨3306532,3605478⟩,
  ⟨3306475,3605425⟩,
  ⟨3306417,3605373⟩,
  ⟨3306359,3605320⟩,
  ⟨3306301,3605268⟩,
  ⟨3306243,3605216⟩,
  ⟨3306186,3605163⟩,
  ⟨3306128,3605111⟩,
  ⟨3306070,3605058⟩,
  ⟨3306012,3605006⟩,
  ⟨3305955,3604954⟩,
  ⟨3305897,3604901⟩,
  ⟨3305839,3604849⟩,
  ⟨3305781,3604796⟩,
  ⟨3305724,3604744⟩
]

theorem screenA114500Block09888_09920 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09888 screenA114500Boundary09920 screenA114500Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9888 screenA114500Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09920_09952 : List CellEndpoint := [
  ⟨3305666,3604692⟩,
  ⟨3305608,3604639⟩,
  ⟨3305551,3604587⟩,
  ⟨3305493,3604535⟩,
  ⟨3305435,3604482⟩,
  ⟨3305377,3604430⟩,
  ⟨3305320,3604378⟩,
  ⟨3305262,3604325⟩,
  ⟨3305204,3604273⟩,
  ⟨3305147,3604221⟩,
  ⟨3305089,3604168⟩,
  ⟨3305031,3604116⟩,
  ⟨3304974,3604064⟩,
  ⟨3304916,3604011⟩,
  ⟨3304858,3603959⟩,
  ⟨3304801,3603907⟩,
  ⟨3304743,3603854⟩,
  ⟨3304685,3603802⟩,
  ⟨3304628,3603750⟩,
  ⟨3304570,3603698⟩,
  ⟨3304512,3603645⟩,
  ⟨3304455,3603593⟩,
  ⟨3304397,3603541⟩,
  ⟨3304339,3603489⟩,
  ⟨3304282,3603436⟩,
  ⟨3304224,3603384⟩,
  ⟨3304167,3603332⟩,
  ⟨3304109,3603280⟩,
  ⟨3304051,3603227⟩,
  ⟨3303994,3603175⟩,
  ⟨3303936,3603123⟩,
  ⟨3303879,3603071⟩
]

theorem screenA114500Block09920_09952 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09920 screenA114500Boundary09952 screenA114500Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9920 screenA114500Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09952_09984 : List CellEndpoint := [
  ⟨3303821,3603018⟩,
  ⟨3303763,3602966⟩,
  ⟨3303706,3602914⟩,
  ⟨3303648,3602862⟩,
  ⟨3303591,3602810⟩,
  ⟨3303533,3602757⟩,
  ⟨3303476,3602705⟩,
  ⟨3303418,3602653⟩,
  ⟨3303360,3602601⟩,
  ⟨3303303,3602549⟩,
  ⟨3303245,3602496⟩,
  ⟨3303188,3602444⟩,
  ⟨3303130,3602392⟩,
  ⟨3303073,3602340⟩,
  ⟨3303015,3602288⟩,
  ⟨3302958,3602236⟩,
  ⟨3302900,3602184⟩,
  ⟨3302843,3602131⟩,
  ⟨3302785,3602079⟩,
  ⟨3302728,3602027⟩,
  ⟨3302670,3601975⟩,
  ⟨3302613,3601923⟩,
  ⟨3302555,3601871⟩,
  ⟨3302498,3601819⟩,
  ⟨3302440,3601767⟩,
  ⟨3302383,3601714⟩,
  ⟨3302325,3601662⟩,
  ⟨3302268,3601610⟩,
  ⟨3302210,3601558⟩,
  ⟨3302153,3601506⟩,
  ⟨3302095,3601454⟩,
  ⟨3302038,3601402⟩
]

theorem screenA114500Block09952_09984 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09952 screenA114500Boundary09984 screenA114500Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9952 screenA114500Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09984_10016 : List CellEndpoint := [
  ⟨3301981,3601350⟩,
  ⟨3301923,3601298⟩,
  ⟨3301866,3601246⟩,
  ⟨3301808,3601194⟩,
  ⟨3301751,3601142⟩,
  ⟨3301693,3601090⟩,
  ⟨3301636,3601037⟩,
  ⟨3301579,3600985⟩,
  ⟨3301521,3600933⟩,
  ⟨3301464,3600881⟩,
  ⟨3301406,3600829⟩,
  ⟨3301349,3600777⟩,
  ⟨3301292,3600725⟩,
  ⟨3301234,3600673⟩,
  ⟨3301177,3600621⟩,
  ⟨3301120,3600569⟩,
  ⟨3301062,3600517⟩,
  ⟨3301005,3600465⟩,
  ⟨3300947,3600413⟩,
  ⟨3300890,3600361⟩,
  ⟨3300833,3600309⟩,
  ⟨3300775,3600257⟩,
  ⟨3300718,3600205⟩,
  ⟨3300661,3600153⟩,
  ⟨3300603,3600101⟩,
  ⟨3300546,3600049⟩,
  ⟨3300489,3599998⟩,
  ⟨3300431,3599946⟩,
  ⟨3300374,3599894⟩,
  ⟨3300317,3599842⟩,
  ⟨3300260,3599790⟩,
  ⟨3300202,3599738⟩
]

theorem screenA114500Block09984_10016 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09984 screenA114500Boundary10016 screenA114500Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 9984 screenA114500Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10016_10048 : List CellEndpoint := [
  ⟨3300145,3599686⟩,
  ⟨3300088,3599634⟩,
  ⟨3300030,3599582⟩,
  ⟨3299973,3599530⟩,
  ⟨3299916,3599478⟩,
  ⟨3299859,3599426⟩,
  ⟨3299801,3599374⟩,
  ⟨3299744,3599323⟩,
  ⟨3299687,3599271⟩,
  ⟨3299630,3599219⟩,
  ⟨3299572,3599167⟩,
  ⟨3299515,3599115⟩,
  ⟨3299458,3599063⟩,
  ⟨3299401,3599011⟩,
  ⟨3299343,3598959⟩,
  ⟨3299286,3598908⟩,
  ⟨3299229,3598856⟩,
  ⟨3299172,3598804⟩,
  ⟨3299114,3598752⟩,
  ⟨3299057,3598700⟩,
  ⟨3299000,3598648⟩,
  ⟨3298943,3598596⟩,
  ⟨3298886,3598545⟩,
  ⟨3298828,3598493⟩,
  ⟨3298771,3598441⟩,
  ⟨3298714,3598389⟩,
  ⟨3298657,3598337⟩,
  ⟨3298600,3598286⟩,
  ⟨3298543,3598234⟩,
  ⟨3298485,3598182⟩,
  ⟨3298428,3598130⟩,
  ⟨3298371,3598078⟩
]

theorem screenA114500Block10016_10048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10016 screenA114500Boundary10048 screenA114500Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10016 screenA114500Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10048_10080 : List CellEndpoint := [
  ⟨3298314,3598027⟩,
  ⟨3298257,3597975⟩,
  ⟨3298200,3597923⟩,
  ⟨3298142,3597871⟩,
  ⟨3298085,3597819⟩,
  ⟨3298028,3597768⟩,
  ⟨3297971,3597716⟩,
  ⟨3297914,3597664⟩,
  ⟨3297857,3597612⟩,
  ⟨3297800,3597561⟩,
  ⟨3297743,3597509⟩,
  ⟨3297685,3597457⟩,
  ⟨3297628,3597406⟩,
  ⟨3297571,3597354⟩,
  ⟨3297514,3597302⟩,
  ⟨3297457,3597250⟩,
  ⟨3297400,3597199⟩,
  ⟨3297343,3597147⟩,
  ⟨3297286,3597095⟩,
  ⟨3297229,3597044⟩,
  ⟨3297172,3596992⟩,
  ⟨3297115,3596940⟩,
  ⟨3297057,3596888⟩,
  ⟨3297000,3596837⟩,
  ⟨3296943,3596785⟩,
  ⟨3296886,3596733⟩,
  ⟨3296829,3596682⟩,
  ⟨3296772,3596630⟩,
  ⟨3296715,3596578⟩,
  ⟨3296658,3596527⟩,
  ⟨3296601,3596475⟩,
  ⟨3296544,3596424⟩
]

theorem screenA114500Block10048_10080 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10048 screenA114500Boundary10080 screenA114500Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10048 screenA114500Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10080_10112 : List CellEndpoint := [
  ⟨3296487,3596372⟩,
  ⟨3296430,3596320⟩,
  ⟨3296373,3596269⟩,
  ⟨3296316,3596217⟩,
  ⟨3296259,3596165⟩,
  ⟨3296202,3596114⟩,
  ⟨3296145,3596062⟩,
  ⟨3296088,3596011⟩,
  ⟨3296031,3595959⟩,
  ⟨3295974,3595907⟩,
  ⟨3295917,3595856⟩,
  ⟨3295860,3595804⟩,
  ⟨3295803,3595753⟩,
  ⟨3295746,3595701⟩,
  ⟨3295689,3595649⟩,
  ⟨3295632,3595598⟩,
  ⟨3295575,3595546⟩,
  ⟨3295518,3595495⟩,
  ⟨3295462,3595443⟩,
  ⟨3295405,3595392⟩,
  ⟨3295348,3595340⟩,
  ⟨3295291,3595288⟩,
  ⟨3295234,3595237⟩,
  ⟨3295177,3595185⟩,
  ⟨3295120,3595134⟩,
  ⟨3295063,3595082⟩,
  ⟨3295006,3595031⟩,
  ⟨3294949,3594979⟩,
  ⟨3294892,3594928⟩,
  ⟨3294836,3594876⟩,
  ⟨3294779,3594825⟩,
  ⟨3294722,3594773⟩
]

theorem screenA114500Block10080_10112 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10080 screenA114500Boundary10112 screenA114500Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10080 screenA114500Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10112_10144 : List CellEndpoint := [
  ⟨3294665,3594722⟩,
  ⟨3294608,3594670⟩,
  ⟨3294551,3594619⟩,
  ⟨3294494,3594567⟩,
  ⟨3294437,3594516⟩,
  ⟨3294381,3594464⟩,
  ⟨3294324,3594413⟩,
  ⟨3294267,3594361⟩,
  ⟨3294210,3594310⟩,
  ⟨3294153,3594258⟩,
  ⟨3294096,3594207⟩,
  ⟨3294040,3594156⟩,
  ⟨3293983,3594104⟩,
  ⟨3293926,3594053⟩,
  ⟨3293869,3594001⟩,
  ⟨3293812,3593950⟩,
  ⟨3293756,3593898⟩,
  ⟨3293699,3593847⟩,
  ⟨3293642,3593796⟩,
  ⟨3293585,3593744⟩,
  ⟨3293528,3593693⟩,
  ⟨3293472,3593641⟩,
  ⟨3293415,3593590⟩,
  ⟨3293358,3593539⟩,
  ⟨3293301,3593487⟩,
  ⟨3293245,3593436⟩,
  ⟨3293188,3593384⟩,
  ⟨3293131,3593333⟩,
  ⟨3293074,3593282⟩,
  ⟨3293018,3593230⟩,
  ⟨3292961,3593179⟩,
  ⟨3292904,3593128⟩
]

theorem screenA114500Block10112_10144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10112 screenA114500Boundary10144 screenA114500Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10112 screenA114500Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10144_10176 : List CellEndpoint := [
  ⟨3292847,3593076⟩,
  ⟨3292791,3593025⟩,
  ⟨3292734,3592973⟩,
  ⟨3292677,3592922⟩,
  ⟨3292620,3592871⟩,
  ⟨3292564,3592819⟩,
  ⟨3292507,3592768⟩,
  ⟨3292450,3592717⟩,
  ⟨3292394,3592665⟩,
  ⟨3292337,3592614⟩,
  ⟨3292280,3592563⟩,
  ⟨3292224,3592512⟩,
  ⟨3292167,3592460⟩,
  ⟨3292110,3592409⟩,
  ⟨3292054,3592358⟩,
  ⟨3291997,3592306⟩,
  ⟨3291940,3592255⟩,
  ⟨3291884,3592204⟩,
  ⟨3291827,3592153⟩,
  ⟨3291770,3592101⟩,
  ⟨3291714,3592050⟩,
  ⟨3291657,3591999⟩,
  ⟨3291600,3591947⟩,
  ⟨3291544,3591896⟩,
  ⟨3291487,3591845⟩,
  ⟨3291430,3591794⟩,
  ⟨3291374,3591742⟩,
  ⟨3291317,3591691⟩,
  ⟨3291261,3591640⟩,
  ⟨3291204,3591589⟩,
  ⟨3291147,3591538⟩,
  ⟨3291091,3591486⟩
]

theorem screenA114500Block10144_10176 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10144 screenA114500Boundary10176 screenA114500Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10144 screenA114500Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10176_10208 : List CellEndpoint := [
  ⟨3291034,3591435⟩,
  ⟨3290978,3591384⟩,
  ⟨3290921,3591333⟩,
  ⟨3290864,3591281⟩,
  ⟨3290808,3591230⟩,
  ⟨3290751,3591179⟩,
  ⟨3290695,3591128⟩,
  ⟨3290638,3591077⟩,
  ⟨3290582,3591026⟩,
  ⟨3290525,3590974⟩,
  ⟨3290468,3590923⟩,
  ⟨3290412,3590872⟩,
  ⟨3290355,3590821⟩,
  ⟨3290299,3590770⟩,
  ⟨3290242,3590719⟩,
  ⟨3290186,3590667⟩,
  ⟨3290129,3590616⟩,
  ⟨3290073,3590565⟩,
  ⟨3290016,3590514⟩,
  ⟨3289960,3590463⟩,
  ⟨3289903,3590412⟩,
  ⟨3289847,3590361⟩,
  ⟨3289790,3590309⟩,
  ⟨3289733,3590258⟩,
  ⟨3289677,3590207⟩,
  ⟨3289620,3590156⟩,
  ⟨3289564,3590105⟩,
  ⟨3289508,3590054⟩,
  ⟨3289451,3590003⟩,
  ⟨3289395,3589952⟩,
  ⟨3289338,3589901⟩,
  ⟨3289282,3589850⟩
]

theorem screenA114500Block10176_10208 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10176 screenA114500Boundary10208 screenA114500Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10176 screenA114500Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10208_10240 : List CellEndpoint := [
  ⟨3289225,3589799⟩,
  ⟨3289169,3589747⟩,
  ⟨3289112,3589696⟩,
  ⟨3289056,3589645⟩,
  ⟨3288999,3589594⟩,
  ⟨3288943,3589543⟩,
  ⟨3288886,3589492⟩,
  ⟨3288830,3589441⟩,
  ⟨3288774,3589390⟩,
  ⟨3288717,3589339⟩,
  ⟨3288661,3589288⟩,
  ⟨3288604,3589237⟩,
  ⟨3288548,3589186⟩,
  ⟨3288492,3589135⟩,
  ⟨3288435,3589084⟩,
  ⟨3288379,3589033⟩,
  ⟨3288322,3588982⟩,
  ⟨3288266,3588931⟩,
  ⟨3288210,3588880⟩,
  ⟨3288153,3588829⟩,
  ⟨3288097,3588778⟩,
  ⟨3288041,3588727⟩,
  ⟨3287984,3588676⟩,
  ⟨3287928,3588625⟩,
  ⟨3287871,3588574⟩,
  ⟨3287815,3588523⟩,
  ⟨3287759,3588472⟩,
  ⟨3287702,3588421⟩,
  ⟨3287646,3588370⟩,
  ⟨3287590,3588319⟩,
  ⟨3287533,3588268⟩,
  ⟨3287477,3588217⟩
]

theorem screenA114500Block10208_10240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10208 screenA114500Boundary10240 screenA114500Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10208 screenA114500Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows09728_09792 : List CellEndpoint := screenA114500Rows09728_09760++screenA114500Rows09760_09792
theorem screenA114500Block09728_09792 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09728 screenA114500Boundary09792 screenA114500Rows09728_09792 :=
  screenA114500Block09728_09760.append screenA114500Block09760_09792

def screenA114500Rows09792_09856 : List CellEndpoint := screenA114500Rows09792_09824++screenA114500Rows09824_09856
theorem screenA114500Block09792_09856 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09792 screenA114500Boundary09856 screenA114500Rows09792_09856 :=
  screenA114500Block09792_09824.append screenA114500Block09824_09856

def screenA114500Rows09728_09856 : List CellEndpoint := screenA114500Rows09728_09792++screenA114500Rows09792_09856
theorem screenA114500Block09728_09856 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09728 screenA114500Boundary09856 screenA114500Rows09728_09856 :=
  screenA114500Block09728_09792.append screenA114500Block09792_09856

def screenA114500Rows09856_09920 : List CellEndpoint := screenA114500Rows09856_09888++screenA114500Rows09888_09920
theorem screenA114500Block09856_09920 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09856 screenA114500Boundary09920 screenA114500Rows09856_09920 :=
  screenA114500Block09856_09888.append screenA114500Block09888_09920

def screenA114500Rows09920_09984 : List CellEndpoint := screenA114500Rows09920_09952++screenA114500Rows09952_09984
theorem screenA114500Block09920_09984 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09920 screenA114500Boundary09984 screenA114500Rows09920_09984 :=
  screenA114500Block09920_09952.append screenA114500Block09952_09984

def screenA114500Rows09856_09984 : List CellEndpoint := screenA114500Rows09856_09920++screenA114500Rows09920_09984
theorem screenA114500Block09856_09984 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09856 screenA114500Boundary09984 screenA114500Rows09856_09984 :=
  screenA114500Block09856_09920.append screenA114500Block09920_09984

def screenA114500Rows09728_09984 : List CellEndpoint := screenA114500Rows09728_09856++screenA114500Rows09856_09984
theorem screenA114500Block09728_09984 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09728 screenA114500Boundary09984 screenA114500Rows09728_09984 :=
  screenA114500Block09728_09856.append screenA114500Block09856_09984

def screenA114500Rows09984_10048 : List CellEndpoint := screenA114500Rows09984_10016++screenA114500Rows10016_10048
theorem screenA114500Block09984_10048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09984 screenA114500Boundary10048 screenA114500Rows09984_10048 :=
  screenA114500Block09984_10016.append screenA114500Block10016_10048

def screenA114500Rows10048_10112 : List CellEndpoint := screenA114500Rows10048_10080++screenA114500Rows10080_10112
theorem screenA114500Block10048_10112 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10048 screenA114500Boundary10112 screenA114500Rows10048_10112 :=
  screenA114500Block10048_10080.append screenA114500Block10080_10112

def screenA114500Rows09984_10112 : List CellEndpoint := screenA114500Rows09984_10048++screenA114500Rows10048_10112
theorem screenA114500Block09984_10112 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09984 screenA114500Boundary10112 screenA114500Rows09984_10112 :=
  screenA114500Block09984_10048.append screenA114500Block10048_10112

def screenA114500Rows10112_10176 : List CellEndpoint := screenA114500Rows10112_10144++screenA114500Rows10144_10176
theorem screenA114500Block10112_10176 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10112 screenA114500Boundary10176 screenA114500Rows10112_10176 :=
  screenA114500Block10112_10144.append screenA114500Block10144_10176

def screenA114500Rows10176_10240 : List CellEndpoint := screenA114500Rows10176_10208++screenA114500Rows10208_10240
theorem screenA114500Block10176_10240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10176 screenA114500Boundary10240 screenA114500Rows10176_10240 :=
  screenA114500Block10176_10208.append screenA114500Block10208_10240

def screenA114500Rows10112_10240 : List CellEndpoint := screenA114500Rows10112_10176++screenA114500Rows10176_10240
theorem screenA114500Block10112_10240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10112 screenA114500Boundary10240 screenA114500Rows10112_10240 :=
  screenA114500Block10112_10176.append screenA114500Block10176_10240

def screenA114500Rows09984_10240 : List CellEndpoint := screenA114500Rows09984_10112++screenA114500Rows10112_10240
theorem screenA114500Block09984_10240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09984 screenA114500Boundary10240 screenA114500Rows09984_10240 :=
  screenA114500Block09984_10112.append screenA114500Block10112_10240

def screenA114500Rows09728_10240 : List CellEndpoint := screenA114500Rows09728_09984++screenA114500Rows09984_10240
theorem screenA114500Block09728_10240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09728 screenA114500Boundary10240 screenA114500Rows09728_10240 :=
  screenA114500Block09728_09984.append screenA114500Block09984_10240

end V8.RealModel.ScreenGrid
