import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows05632_05664 : List CellEndpoint := [
  ⟨3613179,3888812⟩,
  ⟨3613087,3888726⟩,
  ⟨3612995,3888640⟩,
  ⟨3612903,3888554⟩,
  ⟨3612811,3888468⟩,
  ⟨3612719,3888381⟩,
  ⟨3612627,3888295⟩,
  ⟨3612534,3888209⟩,
  ⟨3612442,3888123⟩,
  ⟨3612350,3888037⟩,
  ⟨3612258,3887951⟩,
  ⟨3612166,3887865⟩,
  ⟨3612074,3887779⟩,
  ⟨3611982,3887693⟩,
  ⟨3611890,3887607⟩,
  ⟨3611798,3887521⟩,
  ⟨3611706,3887435⟩,
  ⟨3611614,3887349⟩,
  ⟨3611523,3887263⟩,
  ⟨3611431,3887177⟩,
  ⟨3611339,3887091⟩,
  ⟨3611247,3887005⟩,
  ⟨3611155,3886919⟩,
  ⟨3611063,3886833⟩,
  ⟨3610971,3886747⟩,
  ⟨3610879,3886662⟩,
  ⟨3610788,3886576⟩,
  ⟨3610696,3886490⟩,
  ⟨3610604,3886404⟩,
  ⟨3610512,3886318⟩,
  ⟨3610421,3886232⟩,
  ⟨3610329,3886147⟩
]

theorem screenA114500Block05632_05664 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05632 screenA114500Boundary05664 screenA114500Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5632 screenA114500Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05664_05696 : List CellEndpoint := [
  ⟨3610237,3886061⟩,
  ⟨3610145,3885975⟩,
  ⟨3610054,3885889⟩,
  ⟨3609962,3885804⟩,
  ⟨3609870,3885718⟩,
  ⟨3609779,3885632⟩,
  ⟨3609687,3885546⟩,
  ⟨3609595,3885461⟩,
  ⟨3609504,3885375⟩,
  ⟨3609412,3885289⟩,
  ⟨3609321,3885204⟩,
  ⟨3609229,3885118⟩,
  ⟨3609137,3885033⟩,
  ⟨3609046,3884947⟩,
  ⟨3608954,3884861⟩,
  ⟨3608863,3884776⟩,
  ⟨3608771,3884690⟩,
  ⟨3608680,3884605⟩,
  ⟨3608588,3884519⟩,
  ⟨3608497,3884434⟩,
  ⟨3608405,3884348⟩,
  ⟨3608314,3884263⟩,
  ⟨3608223,3884177⟩,
  ⟨3608131,3884092⟩,
  ⟨3608040,3884006⟩,
  ⟨3607948,3883921⟩,
  ⟨3607857,3883835⟩,
  ⟨3607766,3883750⟩,
  ⟨3607674,3883665⟩,
  ⟨3607583,3883579⟩,
  ⟨3607492,3883494⟩,
  ⟨3607400,3883409⟩
]

theorem screenA114500Block05664_05696 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05664 screenA114500Boundary05696 screenA114500Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5664 screenA114500Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05696_05728 : List CellEndpoint := [
  ⟨3607309,3883323⟩,
  ⟨3607218,3883238⟩,
  ⟨3607127,3883153⟩,
  ⟨3607035,3883067⟩,
  ⟨3606944,3882982⟩,
  ⟨3606853,3882897⟩,
  ⟨3606762,3882811⟩,
  ⟨3606671,3882726⟩,
  ⟨3606579,3882641⟩,
  ⟨3606488,3882556⟩,
  ⟨3606397,3882470⟩,
  ⟨3606306,3882385⟩,
  ⟨3606215,3882300⟩,
  ⟨3606124,3882215⟩,
  ⟨3606033,3882130⟩,
  ⟨3605942,3882045⟩,
  ⟨3605851,3881959⟩,
  ⟨3605759,3881874⟩,
  ⟨3605668,3881789⟩,
  ⟨3605577,3881704⟩,
  ⟨3605486,3881619⟩,
  ⟨3605395,3881534⟩,
  ⟨3605304,3881449⟩,
  ⟨3605213,3881364⟩,
  ⟨3605122,3881279⟩,
  ⟨3605032,3881194⟩,
  ⟨3604941,3881109⟩,
  ⟨3604850,3881024⟩,
  ⟨3604759,3880939⟩,
  ⟨3604668,3880854⟩,
  ⟨3604577,3880769⟩,
  ⟨3604486,3880684⟩
]

theorem screenA114500Block05696_05728 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05696 screenA114500Boundary05728 screenA114500Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5696 screenA114500Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05728_05760 : List CellEndpoint := [
  ⟨3604395,3880599⟩,
  ⟨3604305,3880514⟩,
  ⟨3604214,3880429⟩,
  ⟨3604123,3880344⟩,
  ⟨3604032,3880260⟩,
  ⟨3603941,3880175⟩,
  ⟨3603851,3880090⟩,
  ⟨3603760,3880005⟩,
  ⟨3603669,3879920⟩,
  ⟨3603578,3879835⟩,
  ⟨3603488,3879751⟩,
  ⟨3603397,3879666⟩,
  ⟨3603306,3879581⟩,
  ⟨3603216,3879496⟩,
  ⟨3603125,3879412⟩,
  ⟨3603034,3879327⟩,
  ⟨3602944,3879242⟩,
  ⟨3602853,3879157⟩,
  ⟨3602763,3879073⟩,
  ⟨3602672,3878988⟩,
  ⟨3602581,3878903⟩,
  ⟨3602491,3878819⟩,
  ⟨3602400,3878734⟩,
  ⟨3602310,3878650⟩,
  ⟨3602219,3878565⟩,
  ⟨3602129,3878480⟩,
  ⟨3602038,3878396⟩,
  ⟨3601948,3878311⟩,
  ⟨3601857,3878227⟩,
  ⟨3601767,3878142⟩,
  ⟨3601676,3878058⟩,
  ⟨3601586,3877973⟩
]

theorem screenA114500Block05728_05760 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05728 screenA114500Boundary05760 screenA114500Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5728 screenA114500Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05760_05792 : List CellEndpoint := [
  ⟨3601496,3877889⟩,
  ⟨3601405,3877804⟩,
  ⟨3601315,3877720⟩,
  ⟨3601224,3877635⟩,
  ⟨3601134,3877551⟩,
  ⟨3601044,3877466⟩,
  ⟨3600953,3877382⟩,
  ⟨3600863,3877297⟩,
  ⟨3600773,3877213⟩,
  ⟨3600683,3877129⟩,
  ⟨3600592,3877044⟩,
  ⟨3600502,3876960⟩,
  ⟨3600412,3876876⟩,
  ⟨3600322,3876791⟩,
  ⟨3600231,3876707⟩,
  ⟨3600141,3876623⟩,
  ⟨3600051,3876538⟩,
  ⟨3599961,3876454⟩,
  ⟨3599871,3876370⟩,
  ⟨3599780,3876286⟩,
  ⟨3599690,3876201⟩,
  ⟨3599600,3876117⟩,
  ⟨3599510,3876033⟩,
  ⟨3599420,3875949⟩,
  ⟨3599330,3875864⟩,
  ⟨3599240,3875780⟩,
  ⟨3599150,3875696⟩,
  ⟨3599060,3875612⟩,
  ⟨3598970,3875528⟩,
  ⟨3598880,3875444⟩,
  ⟨3598790,3875360⟩,
  ⟨3598700,3875275⟩
]

theorem screenA114500Block05760_05792 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05760 screenA114500Boundary05792 screenA114500Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5760 screenA114500Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05792_05824 : List CellEndpoint := [
  ⟨3598610,3875191⟩,
  ⟨3598520,3875107⟩,
  ⟨3598430,3875023⟩,
  ⟨3598340,3874939⟩,
  ⟨3598250,3874855⟩,
  ⟨3598160,3874771⟩,
  ⟨3598070,3874687⟩,
  ⟨3597980,3874603⟩,
  ⟨3597890,3874519⟩,
  ⟨3597800,3874435⟩,
  ⟨3597711,3874351⟩,
  ⟨3597621,3874267⟩,
  ⟨3597531,3874183⟩,
  ⟨3597441,3874099⟩,
  ⟨3597351,3874015⟩,
  ⟨3597262,3873932⟩,
  ⟨3597172,3873848⟩,
  ⟨3597082,3873764⟩,
  ⟨3596992,3873680⟩,
  ⟨3596903,3873596⟩,
  ⟨3596813,3873512⟩,
  ⟨3596723,3873428⟩,
  ⟨3596634,3873345⟩,
  ⟨3596544,3873261⟩,
  ⟨3596454,3873177⟩,
  ⟨3596365,3873093⟩,
  ⟨3596275,3873010⟩,
  ⟨3596185,3872926⟩,
  ⟨3596096,3872842⟩,
  ⟨3596006,3872758⟩,
  ⟨3595917,3872675⟩,
  ⟨3595827,3872591⟩
]

theorem screenA114500Block05792_05824 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05792 screenA114500Boundary05824 screenA114500Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5792 screenA114500Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05824_05856 : List CellEndpoint := [
  ⟨3595737,3872507⟩,
  ⟨3595648,3872424⟩,
  ⟨3595558,3872340⟩,
  ⟨3595469,3872256⟩,
  ⟨3595379,3872173⟩,
  ⟨3595290,3872089⟩,
  ⟨3595200,3872006⟩,
  ⟨3595111,3871922⟩,
  ⟨3595022,3871838⟩,
  ⟨3594932,3871755⟩,
  ⟨3594843,3871671⟩,
  ⟨3594753,3871588⟩,
  ⟨3594664,3871504⟩,
  ⟨3594575,3871421⟩,
  ⟨3594485,3871337⟩,
  ⟨3594396,3871254⟩,
  ⟨3594306,3871170⟩,
  ⟨3594217,3871087⟩,
  ⟨3594128,3871003⟩,
  ⟨3594039,3870920⟩,
  ⟨3593949,3870836⟩,
  ⟨3593860,3870753⟩,
  ⟨3593771,3870670⟩,
  ⟨3593681,3870586⟩,
  ⟨3593592,3870503⟩,
  ⟨3593503,3870419⟩,
  ⟨3593414,3870336⟩,
  ⟨3593325,3870253⟩,
  ⟨3593235,3870169⟩,
  ⟨3593146,3870086⟩,
  ⟨3593057,3870003⟩,
  ⟨3592968,3869920⟩
]

theorem screenA114500Block05824_05856 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05824 screenA114500Boundary05856 screenA114500Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5824 screenA114500Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05856_05888 : List CellEndpoint := [
  ⟨3592879,3869836⟩,
  ⟨3592790,3869753⟩,
  ⟨3592701,3869670⟩,
  ⟨3592611,3869587⟩,
  ⟨3592522,3869503⟩,
  ⟨3592433,3869420⟩,
  ⟨3592344,3869337⟩,
  ⟨3592255,3869254⟩,
  ⟨3592166,3869171⟩,
  ⟨3592077,3869087⟩,
  ⟨3591988,3869004⟩,
  ⟨3591899,3868921⟩,
  ⟨3591810,3868838⟩,
  ⟨3591721,3868755⟩,
  ⟨3591632,3868672⟩,
  ⟨3591543,3868589⟩,
  ⟨3591454,3868506⟩,
  ⟨3591366,3868423⟩,
  ⟨3591277,3868340⟩,
  ⟨3591188,3868257⟩,
  ⟨3591099,3868174⟩,
  ⟨3591010,3868091⟩,
  ⟨3590921,3868008⟩,
  ⟨3590832,3867925⟩,
  ⟨3590744,3867842⟩,
  ⟨3590655,3867759⟩,
  ⟨3590566,3867676⟩,
  ⟨3590477,3867593⟩,
  ⟨3590388,3867510⟩,
  ⟨3590300,3867427⟩,
  ⟨3590211,3867344⟩,
  ⟨3590122,3867261⟩
]

theorem screenA114500Block05856_05888 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05856 screenA114500Boundary05888 screenA114500Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5856 screenA114500Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05888_05920 : List CellEndpoint := [
  ⟨3590033,3867178⟩,
  ⟨3589945,3867095⟩,
  ⟨3589856,3867013⟩,
  ⟨3589767,3866930⟩,
  ⟨3589679,3866847⟩,
  ⟨3589590,3866764⟩,
  ⟨3589501,3866681⟩,
  ⟨3589413,3866598⟩,
  ⟨3589324,3866516⟩,
  ⟨3589236,3866433⟩,
  ⟨3589147,3866350⟩,
  ⟨3589058,3866267⟩,
  ⟨3588970,3866185⟩,
  ⟨3588881,3866102⟩,
  ⟨3588793,3866019⟩,
  ⟨3588704,3865937⟩,
  ⟨3588616,3865854⟩,
  ⟨3588527,3865771⟩,
  ⟨3588439,3865689⟩,
  ⟨3588350,3865606⟩,
  ⟨3588262,3865523⟩,
  ⟨3588173,3865441⟩,
  ⟨3588085,3865358⟩,
  ⟨3587997,3865276⟩,
  ⟨3587908,3865193⟩,
  ⟨3587820,3865111⟩,
  ⟨3587731,3865028⟩,
  ⟨3587643,3864945⟩,
  ⟨3587555,3864863⟩,
  ⟨3587466,3864780⟩,
  ⟨3587378,3864698⟩,
  ⟨3587290,3864615⟩
]

theorem screenA114500Block05888_05920 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05888 screenA114500Boundary05920 screenA114500Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5888 screenA114500Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05920_05952 : List CellEndpoint := [
  ⟨3587201,3864533⟩,
  ⟨3587113,3864450⟩,
  ⟨3587025,3864368⟩,
  ⟨3586937,3864286⟩,
  ⟨3586848,3864203⟩,
  ⟨3586760,3864121⟩,
  ⟨3586672,3864038⟩,
  ⟨3586584,3863956⟩,
  ⟨3586495,3863874⟩,
  ⟨3586407,3863791⟩,
  ⟨3586319,3863709⟩,
  ⟨3586231,3863627⟩,
  ⟨3586143,3863544⟩,
  ⟨3586055,3863462⟩,
  ⟨3585967,3863380⟩,
  ⟨3585878,3863297⟩,
  ⟨3585790,3863215⟩,
  ⟨3585702,3863133⟩,
  ⟨3585614,3863051⟩,
  ⟨3585526,3862968⟩,
  ⟨3585438,3862886⟩,
  ⟨3585350,3862804⟩,
  ⟨3585262,3862722⟩,
  ⟨3585174,3862639⟩,
  ⟨3585086,3862557⟩,
  ⟨3584998,3862475⟩,
  ⟨3584910,3862393⟩,
  ⟨3584822,3862311⟩,
  ⟨3584734,3862229⟩,
  ⟨3584646,3862147⟩,
  ⟨3584558,3862064⟩,
  ⟨3584470,3861982⟩
]

theorem screenA114500Block05920_05952 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05920 screenA114500Boundary05952 screenA114500Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5920 screenA114500Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05952_05984 : List CellEndpoint := [
  ⟨3584383,3861900⟩,
  ⟨3584295,3861818⟩,
  ⟨3584207,3861736⟩,
  ⟨3584119,3861654⟩,
  ⟨3584031,3861572⟩,
  ⟨3583943,3861490⟩,
  ⟨3583855,3861408⟩,
  ⟨3583768,3861326⟩,
  ⟨3583680,3861244⟩,
  ⟨3583592,3861162⟩,
  ⟨3583504,3861080⟩,
  ⟨3583417,3860998⟩,
  ⟨3583329,3860916⟩,
  ⟨3583241,3860834⟩,
  ⟨3583153,3860752⟩,
  ⟨3583066,3860671⟩,
  ⟨3582978,3860589⟩,
  ⟨3582890,3860507⟩,
  ⟨3582803,3860425⟩,
  ⟨3582715,3860343⟩,
  ⟨3582627,3860261⟩,
  ⟨3582540,3860179⟩,
  ⟨3582452,3860098⟩,
  ⟨3582364,3860016⟩,
  ⟨3582277,3859934⟩,
  ⟨3582189,3859852⟩,
  ⟨3582102,3859770⟩,
  ⟨3582014,3859689⟩,
  ⟨3581927,3859607⟩,
  ⟨3581839,3859525⟩,
  ⟨3581752,3859444⟩,
  ⟨3581664,3859362⟩
]

theorem screenA114500Block05952_05984 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05952 screenA114500Boundary05984 screenA114500Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5952 screenA114500Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05984_06016 : List CellEndpoint := [
  ⟨3581577,3859280⟩,
  ⟨3581489,3859198⟩,
  ⟨3581402,3859117⟩,
  ⟨3581314,3859035⟩,
  ⟨3581227,3858954⟩,
  ⟨3581139,3858872⟩,
  ⟨3581052,3858790⟩,
  ⟨3580965,3858709⟩,
  ⟨3580877,3858627⟩,
  ⟨3580790,3858545⟩,
  ⟨3580702,3858464⟩,
  ⟨3580615,3858382⟩,
  ⟨3580528,3858301⟩,
  ⟨3580440,3858219⟩,
  ⟨3580353,3858138⟩,
  ⟨3580266,3858056⟩,
  ⟨3580178,3857975⟩,
  ⟨3580091,3857893⟩,
  ⟨3580004,3857812⟩,
  ⟨3579917,3857730⟩,
  ⟨3579829,3857649⟩,
  ⟨3579742,3857567⟩,
  ⟨3579655,3857486⟩,
  ⟨3579568,3857405⟩,
  ⟨3579481,3857323⟩,
  ⟨3579393,3857242⟩,
  ⟨3579306,3857160⟩,
  ⟨3579219,3857079⟩,
  ⟨3579132,3856998⟩,
  ⟨3579045,3856916⟩,
  ⟨3578958,3856835⟩,
  ⟨3578871,3856754⟩
]

theorem screenA114500Block05984_06016 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05984 screenA114500Boundary06016 screenA114500Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 5984 screenA114500Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06016_06048 : List CellEndpoint := [
  ⟨3578783,3856672⟩,
  ⟨3578696,3856591⟩,
  ⟨3578609,3856510⟩,
  ⟨3578522,3856429⟩,
  ⟨3578435,3856347⟩,
  ⟨3578348,3856266⟩,
  ⟨3578261,3856185⟩,
  ⟨3578174,3856104⟩,
  ⟨3578087,3856022⟩,
  ⟨3578000,3855941⟩,
  ⟨3577913,3855860⟩,
  ⟨3577826,3855779⟩,
  ⟨3577739,3855698⟩,
  ⟨3577652,3855617⟩,
  ⟨3577565,3855535⟩,
  ⟨3577479,3855454⟩,
  ⟨3577392,3855373⟩,
  ⟨3577305,3855292⟩,
  ⟨3577218,3855211⟩,
  ⟨3577131,3855130⟩,
  ⟨3577044,3855049⟩,
  ⟨3576957,3854968⟩,
  ⟨3576871,3854887⟩,
  ⟨3576784,3854806⟩,
  ⟨3576697,3854725⟩,
  ⟨3576610,3854644⟩,
  ⟨3576523,3854563⟩,
  ⟨3576437,3854482⟩,
  ⟨3576350,3854401⟩,
  ⟨3576263,3854320⟩,
  ⟨3576176,3854239⟩,
  ⟨3576090,3854158⟩
]

theorem screenA114500Block06016_06048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06016 screenA114500Boundary06048 screenA114500Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6016 screenA114500Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06048_06080 : List CellEndpoint := [
  ⟨3576003,3854077⟩,
  ⟨3575916,3853996⟩,
  ⟨3575830,3853915⟩,
  ⟨3575743,3853834⟩,
  ⟨3575656,3853753⟩,
  ⟨3575570,3853672⟩,
  ⟨3575483,3853592⟩,
  ⟨3575397,3853511⟩,
  ⟨3575310,3853430⟩,
  ⟨3575223,3853349⟩,
  ⟨3575137,3853268⟩,
  ⟨3575050,3853188⟩,
  ⟨3574964,3853107⟩,
  ⟨3574877,3853026⟩,
  ⟨3574791,3852945⟩,
  ⟨3574704,3852864⟩,
  ⟨3574618,3852784⟩,
  ⟨3574531,3852703⟩,
  ⟨3574445,3852622⟩,
  ⟨3574358,3852542⟩,
  ⟨3574272,3852461⟩,
  ⟨3574185,3852380⟩,
  ⟨3574099,3852300⟩,
  ⟨3574012,3852219⟩,
  ⟨3573926,3852138⟩,
  ⟨3573840,3852058⟩,
  ⟨3573753,3851977⟩,
  ⟨3573667,3851896⟩,
  ⟨3573581,3851816⟩,
  ⟨3573494,3851735⟩,
  ⟨3573408,3851655⟩,
  ⟨3573322,3851574⟩
]

theorem screenA114500Block06048_06080 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06048 screenA114500Boundary06080 screenA114500Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6048 screenA114500Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06080_06112 : List CellEndpoint := [
  ⟨3573235,3851494⟩,
  ⟨3573149,3851413⟩,
  ⟨3573063,3851333⟩,
  ⟨3572976,3851252⟩,
  ⟨3572890,3851172⟩,
  ⟨3572804,3851091⟩,
  ⟨3572718,3851011⟩,
  ⟨3572631,3850930⟩,
  ⟨3572545,3850850⟩,
  ⟨3572459,3850769⟩,
  ⟨3572373,3850689⟩,
  ⟨3572287,3850608⟩,
  ⟨3572201,3850528⟩,
  ⟨3572114,3850448⟩,
  ⟨3572028,3850367⟩,
  ⟨3571942,3850287⟩,
  ⟨3571856,3850206⟩,
  ⟨3571770,3850126⟩,
  ⟨3571684,3850046⟩,
  ⟨3571598,3849965⟩,
  ⟨3571512,3849885⟩,
  ⟨3571426,3849805⟩,
  ⟨3571340,3849725⟩,
  ⟨3571254,3849644⟩,
  ⟨3571168,3849564⟩,
  ⟨3571082,3849484⟩,
  ⟨3570996,3849403⟩,
  ⟨3570910,3849323⟩,
  ⟨3570824,3849243⟩,
  ⟨3570738,3849163⟩,
  ⟨3570652,3849083⟩,
  ⟨3570566,3849002⟩
]

theorem screenA114500Block06080_06112 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06080 screenA114500Boundary06112 screenA114500Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6080 screenA114500Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06112_06144 : List CellEndpoint := [
  ⟨3570480,3848922⟩,
  ⟨3570394,3848842⟩,
  ⟨3570308,3848762⟩,
  ⟨3570222,3848682⟩,
  ⟨3570136,3848602⟩,
  ⟨3570050,3848522⟩,
  ⟨3569965,3848441⟩,
  ⟨3569879,3848361⟩,
  ⟨3569793,3848281⟩,
  ⟨3569707,3848201⟩,
  ⟨3569621,3848121⟩,
  ⟨3569536,3848041⟩,
  ⟨3569450,3847961⟩,
  ⟨3569364,3847881⟩,
  ⟨3569278,3847801⟩,
  ⟨3569193,3847721⟩,
  ⟨3569107,3847641⟩,
  ⟨3569021,3847561⟩,
  ⟨3568935,3847481⟩,
  ⟨3568850,3847401⟩,
  ⟨3568764,3847321⟩,
  ⟨3568678,3847241⟩,
  ⟨3568593,3847161⟩,
  ⟨3568507,3847082⟩,
  ⟨3568421,3847002⟩,
  ⟨3568336,3846922⟩,
  ⟨3568250,3846842⟩,
  ⟨3568165,3846762⟩,
  ⟨3568079,3846682⟩,
  ⟨3567993,3846602⟩,
  ⟨3567908,3846522⟩,
  ⟨3567822,3846443⟩
]

theorem screenA114500Block06112_06144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06112 screenA114500Boundary06144 screenA114500Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6112 screenA114500Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows05632_05696 : List CellEndpoint := screenA114500Rows05632_05664++screenA114500Rows05664_05696
theorem screenA114500Block05632_05696 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05632 screenA114500Boundary05696 screenA114500Rows05632_05696 :=
  screenA114500Block05632_05664.append screenA114500Block05664_05696

def screenA114500Rows05696_05760 : List CellEndpoint := screenA114500Rows05696_05728++screenA114500Rows05728_05760
theorem screenA114500Block05696_05760 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05696 screenA114500Boundary05760 screenA114500Rows05696_05760 :=
  screenA114500Block05696_05728.append screenA114500Block05728_05760

def screenA114500Rows05632_05760 : List CellEndpoint := screenA114500Rows05632_05696++screenA114500Rows05696_05760
theorem screenA114500Block05632_05760 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05632 screenA114500Boundary05760 screenA114500Rows05632_05760 :=
  screenA114500Block05632_05696.append screenA114500Block05696_05760

def screenA114500Rows05760_05824 : List CellEndpoint := screenA114500Rows05760_05792++screenA114500Rows05792_05824
theorem screenA114500Block05760_05824 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05760 screenA114500Boundary05824 screenA114500Rows05760_05824 :=
  screenA114500Block05760_05792.append screenA114500Block05792_05824

def screenA114500Rows05824_05888 : List CellEndpoint := screenA114500Rows05824_05856++screenA114500Rows05856_05888
theorem screenA114500Block05824_05888 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05824 screenA114500Boundary05888 screenA114500Rows05824_05888 :=
  screenA114500Block05824_05856.append screenA114500Block05856_05888

def screenA114500Rows05760_05888 : List CellEndpoint := screenA114500Rows05760_05824++screenA114500Rows05824_05888
theorem screenA114500Block05760_05888 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05760 screenA114500Boundary05888 screenA114500Rows05760_05888 :=
  screenA114500Block05760_05824.append screenA114500Block05824_05888

def screenA114500Rows05632_05888 : List CellEndpoint := screenA114500Rows05632_05760++screenA114500Rows05760_05888
theorem screenA114500Block05632_05888 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05632 screenA114500Boundary05888 screenA114500Rows05632_05888 :=
  screenA114500Block05632_05760.append screenA114500Block05760_05888

def screenA114500Rows05888_05952 : List CellEndpoint := screenA114500Rows05888_05920++screenA114500Rows05920_05952
theorem screenA114500Block05888_05952 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05888 screenA114500Boundary05952 screenA114500Rows05888_05952 :=
  screenA114500Block05888_05920.append screenA114500Block05920_05952

def screenA114500Rows05952_06016 : List CellEndpoint := screenA114500Rows05952_05984++screenA114500Rows05984_06016
theorem screenA114500Block05952_06016 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05952 screenA114500Boundary06016 screenA114500Rows05952_06016 :=
  screenA114500Block05952_05984.append screenA114500Block05984_06016

def screenA114500Rows05888_06016 : List CellEndpoint := screenA114500Rows05888_05952++screenA114500Rows05952_06016
theorem screenA114500Block05888_06016 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05888 screenA114500Boundary06016 screenA114500Rows05888_06016 :=
  screenA114500Block05888_05952.append screenA114500Block05952_06016

def screenA114500Rows06016_06080 : List CellEndpoint := screenA114500Rows06016_06048++screenA114500Rows06048_06080
theorem screenA114500Block06016_06080 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06016 screenA114500Boundary06080 screenA114500Rows06016_06080 :=
  screenA114500Block06016_06048.append screenA114500Block06048_06080

def screenA114500Rows06080_06144 : List CellEndpoint := screenA114500Rows06080_06112++screenA114500Rows06112_06144
theorem screenA114500Block06080_06144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06080 screenA114500Boundary06144 screenA114500Rows06080_06144 :=
  screenA114500Block06080_06112.append screenA114500Block06112_06144

def screenA114500Rows06016_06144 : List CellEndpoint := screenA114500Rows06016_06080++screenA114500Rows06080_06144
theorem screenA114500Block06016_06144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06016 screenA114500Boundary06144 screenA114500Rows06016_06144 :=
  screenA114500Block06016_06080.append screenA114500Block06080_06144

def screenA114500Rows05888_06144 : List CellEndpoint := screenA114500Rows05888_06016++screenA114500Rows06016_06144
theorem screenA114500Block05888_06144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05888 screenA114500Boundary06144 screenA114500Rows05888_06144 :=
  screenA114500Block05888_06016.append screenA114500Block06016_06144

def screenA114500Rows05632_06144 : List CellEndpoint := screenA114500Rows05632_05888++screenA114500Rows05888_06144
theorem screenA114500Block05632_06144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05632 screenA114500Boundary06144 screenA114500Rows05632_06144 :=
  screenA114500Block05632_05888.append screenA114500Block05888_06144

end V8.RealModel.ScreenGrid
