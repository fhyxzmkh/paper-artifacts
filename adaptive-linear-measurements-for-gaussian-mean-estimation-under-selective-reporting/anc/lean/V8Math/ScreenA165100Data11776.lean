import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows11776_11808 : List CellEndpoint := [
  ⟨3317392,3617815⟩,
  ⟨3317343,3617771⟩,
  ⟨3317294,3617727⟩,
  ⟨3317245,3617683⟩,
  ⟨3317196,3617639⟩,
  ⟨3317147,3617595⟩,
  ⟨3317098,3617551⟩,
  ⟨3317049,3617507⟩,
  ⟨3317000,3617463⟩,
  ⟨3316951,3617419⟩,
  ⟨3316902,3617375⟩,
  ⟨3316853,3617332⟩,
  ⟨3316804,3617288⟩,
  ⟨3316755,3617244⟩,
  ⟨3316706,3617200⟩,
  ⟨3316657,3617156⟩,
  ⟨3316608,3617112⟩,
  ⟨3316559,3617068⟩,
  ⟨3316510,3617024⟩,
  ⟨3316461,3616980⟩,
  ⟨3316412,3616936⟩,
  ⟨3316363,3616892⟩,
  ⟨3316314,3616848⟩,
  ⟨3316265,3616805⟩,
  ⟨3316216,3616761⟩,
  ⟨3316167,3616717⟩,
  ⟨3316118,3616673⟩,
  ⟨3316069,3616629⟩,
  ⟨3316020,3616585⟩,
  ⟨3315971,3616541⟩,
  ⟨3315922,3616497⟩,
  ⟨3315873,3616454⟩
]

theorem screenA165100Block11776_11808 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11776 screenA165100Boundary11808 screenA165100Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11776 screenA165100Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11808_11840 : List CellEndpoint := [
  ⟨3315824,3616410⟩,
  ⟨3315775,3616366⟩,
  ⟨3315726,3616322⟩,
  ⟨3315677,3616278⟩,
  ⟨3315628,3616234⟩,
  ⟨3315580,3616190⟩,
  ⟨3315531,3616147⟩,
  ⟨3315482,3616103⟩,
  ⟨3315433,3616059⟩,
  ⟨3315384,3616015⟩,
  ⟨3315335,3615971⟩,
  ⟨3315286,3615927⟩,
  ⟨3315237,3615884⟩,
  ⟨3315188,3615840⟩,
  ⟨3315139,3615796⟩,
  ⟨3315090,3615752⟩,
  ⟨3315041,3615708⟩,
  ⟨3314993,3615664⟩,
  ⟨3314944,3615621⟩,
  ⟨3314895,3615577⟩,
  ⟨3314846,3615533⟩,
  ⟨3314797,3615489⟩,
  ⟨3314748,3615445⟩,
  ⟨3314699,3615402⟩,
  ⟨3314650,3615358⟩,
  ⟨3314601,3615314⟩,
  ⟨3314553,3615270⟩,
  ⟨3314504,3615226⟩,
  ⟨3314455,3615183⟩,
  ⟨3314406,3615139⟩,
  ⟨3314357,3615095⟩,
  ⟨3314308,3615051⟩
]

theorem screenA165100Block11808_11840 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11808 screenA165100Boundary11840 screenA165100Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11808 screenA165100Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11840_11872 : List CellEndpoint := [
  ⟨3314259,3615008⟩,
  ⟨3314211,3614964⟩,
  ⟨3314162,3614920⟩,
  ⟨3314113,3614876⟩,
  ⟨3314064,3614833⟩,
  ⟨3314015,3614789⟩,
  ⟨3313966,3614745⟩,
  ⟨3313918,3614701⟩,
  ⟨3313869,3614658⟩,
  ⟨3313820,3614614⟩,
  ⟨3313771,3614570⟩,
  ⟨3313722,3614526⟩,
  ⟨3313674,3614483⟩,
  ⟨3313625,3614439⟩,
  ⟨3313576,3614395⟩,
  ⟨3313527,3614352⟩,
  ⟨3313478,3614308⟩,
  ⟨3313430,3614264⟩,
  ⟨3313381,3614220⟩,
  ⟨3313332,3614177⟩,
  ⟨3313283,3614133⟩,
  ⟨3313234,3614089⟩,
  ⟨3313186,3614046⟩,
  ⟨3313137,3614002⟩,
  ⟨3313088,3613958⟩,
  ⟨3313039,3613915⟩,
  ⟨3312991,3613871⟩,
  ⟨3312942,3613827⟩,
  ⟨3312893,3613784⟩,
  ⟨3312844,3613740⟩,
  ⟨3312796,3613696⟩,
  ⟨3312747,3613653⟩
]

theorem screenA165100Block11840_11872 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11840 screenA165100Boundary11872 screenA165100Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11840 screenA165100Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11872_11904 : List CellEndpoint := [
  ⟨3312698,3613609⟩,
  ⟨3312649,3613565⟩,
  ⟨3312601,3613522⟩,
  ⟨3312552,3613478⟩,
  ⟨3312503,3613434⟩,
  ⟨3312454,3613391⟩,
  ⟨3312406,3613347⟩,
  ⟨3312357,3613303⟩,
  ⟨3312308,3613260⟩,
  ⟨3312260,3613216⟩,
  ⟨3312211,3613173⟩,
  ⟨3312162,3613129⟩,
  ⟨3312113,3613085⟩,
  ⟨3312065,3613042⟩,
  ⟨3312016,3612998⟩,
  ⟨3311967,3612954⟩,
  ⟨3311919,3612911⟩,
  ⟨3311870,3612867⟩,
  ⟨3311821,3612824⟩,
  ⟨3311773,3612780⟩,
  ⟨3311724,3612736⟩,
  ⟨3311675,3612693⟩,
  ⟨3311627,3612649⟩,
  ⟨3311578,3612606⟩,
  ⟨3311529,3612562⟩,
  ⟨3311481,3612518⟩,
  ⟨3311432,3612475⟩,
  ⟨3311383,3612431⟩,
  ⟨3311335,3612388⟩,
  ⟨3311286,3612344⟩,
  ⟨3311237,3612301⟩,
  ⟨3311189,3612257⟩
]

theorem screenA165100Block11872_11904 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11872 screenA165100Boundary11904 screenA165100Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11872 screenA165100Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11904_11936 : List CellEndpoint := [
  ⟨3311140,3612214⟩,
  ⟨3311091,3612170⟩,
  ⟨3311043,3612126⟩,
  ⟨3310994,3612083⟩,
  ⟨3310945,3612039⟩,
  ⟨3310897,3611996⟩,
  ⟨3310848,3611952⟩,
  ⟨3310799,3611909⟩,
  ⟨3310751,3611865⟩,
  ⟨3310702,3611822⟩,
  ⟨3310654,3611778⟩,
  ⟨3310605,3611735⟩,
  ⟨3310556,3611691⟩,
  ⟨3310508,3611648⟩,
  ⟨3310459,3611604⟩,
  ⟨3310410,3611561⟩,
  ⟨3310362,3611517⟩,
  ⟨3310313,3611474⟩,
  ⟨3310265,3611430⟩,
  ⟨3310216,3611387⟩,
  ⟨3310167,3611343⟩,
  ⟨3310119,3611300⟩,
  ⟨3310070,3611256⟩,
  ⟨3310022,3611213⟩,
  ⟨3309973,3611169⟩,
  ⟨3309925,3611126⟩,
  ⟨3309876,3611082⟩,
  ⟨3309827,3611039⟩,
  ⟨3309779,3610995⟩,
  ⟨3309730,3610952⟩,
  ⟨3309682,3610908⟩,
  ⟨3309633,3610865⟩
]

theorem screenA165100Block11904_11936 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11904 screenA165100Boundary11936 screenA165100Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11904 screenA165100Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11936_11968 : List CellEndpoint := [
  ⟨3309585,3610821⟩,
  ⟨3309536,3610778⟩,
  ⟨3309487,3610734⟩,
  ⟨3309439,3610691⟩,
  ⟨3309390,3610648⟩,
  ⟨3309342,3610604⟩,
  ⟨3309293,3610561⟩,
  ⟨3309245,3610517⟩,
  ⟨3309196,3610474⟩,
  ⟨3309148,3610430⟩,
  ⟨3309099,3610387⟩,
  ⟨3309051,3610344⟩,
  ⟨3309002,3610300⟩,
  ⟨3308954,3610257⟩,
  ⟨3308905,3610213⟩,
  ⟨3308857,3610170⟩,
  ⟨3308808,3610126⟩,
  ⟨3308760,3610083⟩,
  ⟨3308711,3610040⟩,
  ⟨3308663,3609996⟩,
  ⟨3308614,3609953⟩,
  ⟨3308566,3609910⟩,
  ⟨3308517,3609866⟩,
  ⟨3308469,3609823⟩,
  ⟨3308420,3609779⟩,
  ⟨3308372,3609736⟩,
  ⟨3308323,3609693⟩,
  ⟨3308275,3609649⟩,
  ⟨3308226,3609606⟩,
  ⟨3308178,3609563⟩,
  ⟨3308129,3609519⟩,
  ⟨3308081,3609476⟩
]

theorem screenA165100Block11936_11968 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11936 screenA165100Boundary11968 screenA165100Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11936 screenA165100Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11968_12000 : List CellEndpoint := [
  ⟨3308033,3609432⟩,
  ⟨3307984,3609389⟩,
  ⟨3307936,3609346⟩,
  ⟨3307887,3609302⟩,
  ⟨3307839,3609259⟩,
  ⟨3307790,3609216⟩,
  ⟨3307742,3609172⟩,
  ⟨3307694,3609129⟩,
  ⟨3307645,3609086⟩,
  ⟨3307597,3609042⟩,
  ⟨3307548,3608999⟩,
  ⟨3307500,3608956⟩,
  ⟨3307451,3608912⟩,
  ⟨3307403,3608869⟩,
  ⟨3307355,3608826⟩,
  ⟨3307306,3608783⟩,
  ⟨3307258,3608739⟩,
  ⟨3307209,3608696⟩,
  ⟨3307161,3608653⟩,
  ⟨3307113,3608609⟩,
  ⟨3307064,3608566⟩,
  ⟨3307016,3608523⟩,
  ⟨3306968,3608479⟩,
  ⟨3306919,3608436⟩,
  ⟨3306871,3608393⟩,
  ⟨3306822,3608350⟩,
  ⟨3306774,3608306⟩,
  ⟨3306726,3608263⟩,
  ⟨3306677,3608220⟩,
  ⟨3306629,3608177⟩,
  ⟨3306581,3608133⟩,
  ⟨3306532,3608090⟩
]

theorem screenA165100Block11968_12000 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11968 screenA165100Boundary12000 screenA165100Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 11968 screenA165100Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12000_12032 : List CellEndpoint := [
  ⟨3306484,3608047⟩,
  ⟨3306436,3608004⟩,
  ⟨3306387,3607960⟩,
  ⟨3306339,3607917⟩,
  ⟨3306291,3607874⟩,
  ⟨3306242,3607831⟩,
  ⟨3306194,3607787⟩,
  ⟨3306146,3607744⟩,
  ⟨3306097,3607701⟩,
  ⟨3306049,3607658⟩,
  ⟨3306001,3607614⟩,
  ⟨3305952,3607571⟩,
  ⟨3305904,3607528⟩,
  ⟨3305856,3607485⟩,
  ⟨3305807,3607442⟩,
  ⟨3305759,3607398⟩,
  ⟨3305711,3607355⟩,
  ⟨3305662,3607312⟩,
  ⟨3305614,3607269⟩,
  ⟨3305566,3607226⟩,
  ⟨3305518,3607182⟩,
  ⟨3305469,3607139⟩,
  ⟨3305421,3607096⟩,
  ⟨3305373,3607053⟩,
  ⟨3305324,3607010⟩,
  ⟨3305276,3606966⟩,
  ⟨3305228,3606923⟩,
  ⟨3305180,3606880⟩,
  ⟨3305131,3606837⟩,
  ⟨3305083,3606794⟩,
  ⟨3305035,3606751⟩,
  ⟨3304987,3606707⟩
]

theorem screenA165100Block12000_12032 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12000 screenA165100Boundary12032 screenA165100Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12000 screenA165100Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12032_12064 : List CellEndpoint := [
  ⟨3304938,3606664⟩,
  ⟨3304890,3606621⟩,
  ⟨3304842,3606578⟩,
  ⟨3304794,3606535⟩,
  ⟨3304745,3606492⟩,
  ⟨3304697,3606449⟩,
  ⟨3304649,3606405⟩,
  ⟨3304601,3606362⟩,
  ⟨3304552,3606319⟩,
  ⟨3304504,3606276⟩,
  ⟨3304456,3606233⟩,
  ⟨3304408,3606190⟩,
  ⟨3304359,3606147⟩,
  ⟨3304311,3606104⟩,
  ⟨3304263,3606061⟩,
  ⟨3304215,3606017⟩,
  ⟨3304167,3605974⟩,
  ⟨3304118,3605931⟩,
  ⟨3304070,3605888⟩,
  ⟨3304022,3605845⟩,
  ⟨3303974,3605802⟩,
  ⟨3303926,3605759⟩,
  ⟨3303877,3605716⟩,
  ⟨3303829,3605673⟩,
  ⟨3303781,3605630⟩,
  ⟨3303733,3605587⟩,
  ⟨3303685,3605543⟩,
  ⟨3303637,3605500⟩,
  ⟨3303588,3605457⟩,
  ⟨3303540,3605414⟩,
  ⟨3303492,3605371⟩,
  ⟨3303444,3605328⟩
]

theorem screenA165100Block12032_12064 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12032 screenA165100Boundary12064 screenA165100Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12032 screenA165100Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12064_12096 : List CellEndpoint := [
  ⟨3303396,3605285⟩,
  ⟨3303348,3605242⟩,
  ⟨3303299,3605199⟩,
  ⟨3303251,3605156⟩,
  ⟨3303203,3605113⟩,
  ⟨3303155,3605070⟩,
  ⟨3303107,3605027⟩,
  ⟨3303059,3604984⟩,
  ⟨3303011,3604941⟩,
  ⟨3302962,3604898⟩,
  ⟨3302914,3604855⟩,
  ⟨3302866,3604812⟩,
  ⟨3302818,3604769⟩,
  ⟨3302770,3604726⟩,
  ⟨3302722,3604683⟩,
  ⟨3302674,3604640⟩,
  ⟨3302626,3604597⟩,
  ⟨3302578,3604554⟩,
  ⟨3302529,3604511⟩,
  ⟨3302481,3604468⟩,
  ⟨3302433,3604425⟩,
  ⟨3302385,3604382⟩,
  ⟨3302337,3604339⟩,
  ⟨3302289,3604296⟩,
  ⟨3302241,3604253⟩,
  ⟨3302193,3604210⟩,
  ⟨3302145,3604167⟩,
  ⟨3302097,3604124⟩,
  ⟨3302049,3604081⟩,
  ⟨3302000,3604038⟩,
  ⟨3301952,3603995⟩,
  ⟨3301904,3603952⟩
]

theorem screenA165100Block12064_12096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12064 screenA165100Boundary12096 screenA165100Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12064 screenA165100Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12096_12128 : List CellEndpoint := [
  ⟨3301856,3603909⟩,
  ⟨3301808,3603866⟩,
  ⟨3301760,3603823⟩,
  ⟨3301712,3603780⟩,
  ⟨3301664,3603737⟩,
  ⟨3301616,3603694⟩,
  ⟨3301568,3603651⟩,
  ⟨3301520,3603608⟩,
  ⟨3301472,3603566⟩,
  ⟨3301424,3603523⟩,
  ⟨3301376,3603480⟩,
  ⟨3301328,3603437⟩,
  ⟨3301280,3603394⟩,
  ⟨3301232,3603351⟩,
  ⟨3301184,3603308⟩,
  ⟨3301136,3603265⟩,
  ⟨3301088,3603222⟩,
  ⟨3301040,3603179⟩,
  ⟨3300992,3603136⟩,
  ⟨3300944,3603094⟩,
  ⟨3300896,3603051⟩,
  ⟨3300848,3603008⟩,
  ⟨3300800,3602965⟩,
  ⟨3300752,3602922⟩,
  ⟨3300704,3602879⟩,
  ⟨3300656,3602836⟩,
  ⟨3300608,3602793⟩,
  ⟨3300560,3602750⟩,
  ⟨3300512,3602708⟩,
  ⟨3300464,3602665⟩,
  ⟨3300416,3602622⟩,
  ⟨3300368,3602579⟩
]

theorem screenA165100Block12096_12128 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12096 screenA165100Boundary12128 screenA165100Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12096 screenA165100Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12128_12160 : List CellEndpoint := [
  ⟨3300320,3602536⟩,
  ⟨3300272,3602493⟩,
  ⟨3300224,3602450⟩,
  ⟨3300176,3602408⟩,
  ⟨3300128,3602365⟩,
  ⟨3300080,3602322⟩,
  ⟨3300032,3602279⟩,
  ⟨3299984,3602236⟩,
  ⟨3299936,3602193⟩,
  ⟨3299888,3602151⟩,
  ⟨3299840,3602108⟩,
  ⟨3299793,3602065⟩,
  ⟨3299745,3602022⟩,
  ⟨3299697,3601979⟩,
  ⟨3299649,3601937⟩,
  ⟨3299601,3601894⟩,
  ⟨3299553,3601851⟩,
  ⟨3299505,3601808⟩,
  ⟨3299457,3601765⟩,
  ⟨3299409,3601723⟩,
  ⟨3299361,3601680⟩,
  ⟨3299313,3601637⟩,
  ⟨3299265,3601594⟩,
  ⟨3299218,3601551⟩,
  ⟨3299170,3601509⟩,
  ⟨3299122,3601466⟩,
  ⟨3299074,3601423⟩,
  ⟨3299026,3601380⟩,
  ⟨3298978,3601337⟩,
  ⟨3298930,3601295⟩,
  ⟨3298882,3601252⟩,
  ⟨3298835,3601209⟩
]

theorem screenA165100Block12128_12160 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12128 screenA165100Boundary12160 screenA165100Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12128 screenA165100Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12160_12192 : List CellEndpoint := [
  ⟨3298787,3601166⟩,
  ⟨3298739,3601124⟩,
  ⟨3298691,3601081⟩,
  ⟨3298643,3601038⟩,
  ⟨3298595,3600995⟩,
  ⟨3298547,3600953⟩,
  ⟨3298500,3600910⟩,
  ⟨3298452,3600867⟩,
  ⟨3298404,3600825⟩,
  ⟨3298356,3600782⟩,
  ⟨3298308,3600739⟩,
  ⟨3298260,3600696⟩,
  ⟨3298213,3600654⟩,
  ⟨3298165,3600611⟩,
  ⟨3298117,3600568⟩,
  ⟨3298069,3600525⟩,
  ⟨3298021,3600483⟩,
  ⟨3297973,3600440⟩,
  ⟨3297926,3600397⟩,
  ⟨3297878,3600355⟩,
  ⟨3297830,3600312⟩,
  ⟨3297782,3600269⟩,
  ⟨3297734,3600227⟩,
  ⟨3297687,3600184⟩,
  ⟨3297639,3600141⟩,
  ⟨3297591,3600099⟩,
  ⟨3297543,3600056⟩,
  ⟨3297495,3600013⟩,
  ⟨3297448,3599971⟩,
  ⟨3297400,3599928⟩,
  ⟨3297352,3599885⟩,
  ⟨3297304,3599843⟩
]

theorem screenA165100Block12160_12192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12160 screenA165100Boundary12192 screenA165100Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12160 screenA165100Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12192_12224 : List CellEndpoint := [
  ⟨3297256,3599800⟩,
  ⟨3297209,3599757⟩,
  ⟨3297161,3599715⟩,
  ⟨3297113,3599672⟩,
  ⟨3297065,3599629⟩,
  ⟨3297018,3599587⟩,
  ⟨3296970,3599544⟩,
  ⟨3296922,3599501⟩,
  ⟨3296874,3599459⟩,
  ⟨3296827,3599416⟩,
  ⟨3296779,3599373⟩,
  ⟨3296731,3599331⟩,
  ⟨3296683,3599288⟩,
  ⟨3296636,3599246⟩,
  ⟨3296588,3599203⟩,
  ⟨3296540,3599160⟩,
  ⟨3296493,3599118⟩,
  ⟨3296445,3599075⟩,
  ⟨3296397,3599033⟩,
  ⟨3296349,3598990⟩,
  ⟨3296302,3598947⟩,
  ⟨3296254,3598905⟩,
  ⟨3296206,3598862⟩,
  ⟨3296159,3598820⟩,
  ⟨3296111,3598777⟩,
  ⟨3296063,3598734⟩,
  ⟨3296015,3598692⟩,
  ⟨3295968,3598649⟩,
  ⟨3295920,3598607⟩,
  ⟨3295872,3598564⟩,
  ⟨3295825,3598522⟩,
  ⟨3295777,3598479⟩
]

theorem screenA165100Block12192_12224 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12192 screenA165100Boundary12224 screenA165100Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12192 screenA165100Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12224_12256 : List CellEndpoint := [
  ⟨3295729,3598436⟩,
  ⟨3295682,3598394⟩,
  ⟨3295634,3598351⟩,
  ⟨3295586,3598309⟩,
  ⟨3295539,3598266⟩,
  ⟨3295491,3598224⟩,
  ⟨3295443,3598181⟩,
  ⟨3295396,3598139⟩,
  ⟨3295348,3598096⟩,
  ⟨3295300,3598053⟩,
  ⟨3295253,3598011⟩,
  ⟨3295205,3597968⟩,
  ⟨3295157,3597926⟩,
  ⟨3295110,3597883⟩,
  ⟨3295062,3597841⟩,
  ⟨3295015,3597798⟩,
  ⟨3294967,3597756⟩,
  ⟨3294919,3597713⟩,
  ⟨3294872,3597671⟩,
  ⟨3294824,3597628⟩,
  ⟨3294776,3597586⟩,
  ⟨3294729,3597543⟩,
  ⟨3294681,3597501⟩,
  ⟨3294634,3597458⟩,
  ⟨3294586,3597416⟩,
  ⟨3294538,3597373⟩,
  ⟨3294491,3597331⟩,
  ⟨3294443,3597288⟩,
  ⟨3294396,3597246⟩,
  ⟨3294348,3597203⟩,
  ⟨3294300,3597161⟩,
  ⟨3294253,3597119⟩
]

theorem screenA165100Block12224_12256 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12224 screenA165100Boundary12256 screenA165100Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12224 screenA165100Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows12256_12288 : List CellEndpoint := [
  ⟨3294205,3597076⟩,
  ⟨3294158,3597034⟩,
  ⟨3294110,3596991⟩,
  ⟨3294062,3596949⟩,
  ⟨3294015,3596906⟩,
  ⟨3293967,3596864⟩,
  ⟨3293920,3596821⟩,
  ⟨3293872,3596779⟩,
  ⟨3293825,3596736⟩,
  ⟨3293777,3596694⟩,
  ⟨3293730,3596652⟩,
  ⟨3293682,3596609⟩,
  ⟨3293634,3596567⟩,
  ⟨3293587,3596524⟩,
  ⟨3293539,3596482⟩,
  ⟨3293492,3596439⟩,
  ⟨3293444,3596397⟩,
  ⟨3293397,3596355⟩,
  ⟨3293349,3596312⟩,
  ⟨3293302,3596270⟩,
  ⟨3293254,3596227⟩,
  ⟨3293207,3596185⟩,
  ⟨3293159,3596143⟩,
  ⟨3293112,3596100⟩,
  ⟨3293064,3596058⟩,
  ⟨3293017,3596015⟩,
  ⟨3292969,3595973⟩,
  ⟨3292922,3595931⟩,
  ⟨3292874,3595888⟩,
  ⟨3292827,3595846⟩,
  ⟨3292779,3595804⟩,
  ⟨3292732,3595761⟩
]

theorem screenA165100Block12256_12288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12256 screenA165100Boundary12288 screenA165100Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 12256 screenA165100Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows11776_11840 : List CellEndpoint := screenA165100Rows11776_11808++screenA165100Rows11808_11840
theorem screenA165100Block11776_11840 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11776 screenA165100Boundary11840 screenA165100Rows11776_11840 :=
  screenA165100Block11776_11808.append screenA165100Block11808_11840

def screenA165100Rows11840_11904 : List CellEndpoint := screenA165100Rows11840_11872++screenA165100Rows11872_11904
theorem screenA165100Block11840_11904 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11840 screenA165100Boundary11904 screenA165100Rows11840_11904 :=
  screenA165100Block11840_11872.append screenA165100Block11872_11904

def screenA165100Rows11776_11904 : List CellEndpoint := screenA165100Rows11776_11840++screenA165100Rows11840_11904
theorem screenA165100Block11776_11904 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11776 screenA165100Boundary11904 screenA165100Rows11776_11904 :=
  screenA165100Block11776_11840.append screenA165100Block11840_11904

def screenA165100Rows11904_11968 : List CellEndpoint := screenA165100Rows11904_11936++screenA165100Rows11936_11968
theorem screenA165100Block11904_11968 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11904 screenA165100Boundary11968 screenA165100Rows11904_11968 :=
  screenA165100Block11904_11936.append screenA165100Block11936_11968

def screenA165100Rows11968_12032 : List CellEndpoint := screenA165100Rows11968_12000++screenA165100Rows12000_12032
theorem screenA165100Block11968_12032 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11968 screenA165100Boundary12032 screenA165100Rows11968_12032 :=
  screenA165100Block11968_12000.append screenA165100Block12000_12032

def screenA165100Rows11904_12032 : List CellEndpoint := screenA165100Rows11904_11968++screenA165100Rows11968_12032
theorem screenA165100Block11904_12032 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11904 screenA165100Boundary12032 screenA165100Rows11904_12032 :=
  screenA165100Block11904_11968.append screenA165100Block11968_12032

def screenA165100Rows11776_12032 : List CellEndpoint := screenA165100Rows11776_11904++screenA165100Rows11904_12032
theorem screenA165100Block11776_12032 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11776 screenA165100Boundary12032 screenA165100Rows11776_12032 :=
  screenA165100Block11776_11904.append screenA165100Block11904_12032

def screenA165100Rows12032_12096 : List CellEndpoint := screenA165100Rows12032_12064++screenA165100Rows12064_12096
theorem screenA165100Block12032_12096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12032 screenA165100Boundary12096 screenA165100Rows12032_12096 :=
  screenA165100Block12032_12064.append screenA165100Block12064_12096

def screenA165100Rows12096_12160 : List CellEndpoint := screenA165100Rows12096_12128++screenA165100Rows12128_12160
theorem screenA165100Block12096_12160 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12096 screenA165100Boundary12160 screenA165100Rows12096_12160 :=
  screenA165100Block12096_12128.append screenA165100Block12128_12160

def screenA165100Rows12032_12160 : List CellEndpoint := screenA165100Rows12032_12096++screenA165100Rows12096_12160
theorem screenA165100Block12032_12160 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12032 screenA165100Boundary12160 screenA165100Rows12032_12160 :=
  screenA165100Block12032_12096.append screenA165100Block12096_12160

def screenA165100Rows12160_12224 : List CellEndpoint := screenA165100Rows12160_12192++screenA165100Rows12192_12224
theorem screenA165100Block12160_12224 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12160 screenA165100Boundary12224 screenA165100Rows12160_12224 :=
  screenA165100Block12160_12192.append screenA165100Block12192_12224

def screenA165100Rows12224_12288 : List CellEndpoint := screenA165100Rows12224_12256++screenA165100Rows12256_12288
theorem screenA165100Block12224_12288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12224 screenA165100Boundary12288 screenA165100Rows12224_12288 :=
  screenA165100Block12224_12256.append screenA165100Block12256_12288

def screenA165100Rows12160_12288 : List CellEndpoint := screenA165100Rows12160_12224++screenA165100Rows12224_12288
theorem screenA165100Block12160_12288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12160 screenA165100Boundary12288 screenA165100Rows12160_12288 :=
  screenA165100Block12160_12224.append screenA165100Block12224_12288

def screenA165100Rows12032_12288 : List CellEndpoint := screenA165100Rows12032_12160++screenA165100Rows12160_12288
theorem screenA165100Block12032_12288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12032 screenA165100Boundary12288 screenA165100Rows12032_12288 :=
  screenA165100Block12032_12160.append screenA165100Block12160_12288

def screenA165100Rows11776_12288 : List CellEndpoint := screenA165100Rows11776_12032++screenA165100Rows12032_12288
theorem screenA165100Block11776_12288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11776 screenA165100Boundary12288 screenA165100Rows11776_12288 :=
  screenA165100Block11776_12032.append screenA165100Block12032_12288

end V8.RealModel.ScreenGrid
