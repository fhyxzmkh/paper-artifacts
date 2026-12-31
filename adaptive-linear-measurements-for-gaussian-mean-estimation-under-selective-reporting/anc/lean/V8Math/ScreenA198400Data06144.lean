import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows06144_06176 : List CellEndpoint := [
  ⟨3719029,3988108⟩,
  ⟨3718946,3988031⟩,
  ⟨3718864,3987954⟩,
  ⟨3718782,3987876⟩,
  ⟨3718699,3987799⟩,
  ⟨3718617,3987722⟩,
  ⟨3718535,3987645⟩,
  ⟨3718452,3987568⟩,
  ⟨3718370,3987491⟩,
  ⟨3718288,3987413⟩,
  ⟨3718205,3987336⟩,
  ⟨3718123,3987259⟩,
  ⟨3718041,3987182⟩,
  ⟨3717959,3987105⟩,
  ⟨3717876,3987028⟩,
  ⟨3717794,3986951⟩,
  ⟨3717712,3986874⟩,
  ⟨3717630,3986797⟩,
  ⟨3717548,3986720⟩,
  ⟨3717465,3986643⟩,
  ⟨3717383,3986566⟩,
  ⟨3717301,3986489⟩,
  ⟨3717219,3986412⟩,
  ⟨3717137,3986335⟩,
  ⟨3717055,3986258⟩,
  ⟨3716973,3986181⟩,
  ⟨3716891,3986104⟩,
  ⟨3716809,3986027⟩,
  ⟨3716726,3985950⟩,
  ⟨3716644,3985873⟩,
  ⟨3716562,3985796⟩,
  ⟨3716480,3985719⟩
]

theorem screenA198400Block06144_06176 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06144 screenA198400Boundary06176 screenA198400Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6144 screenA198400Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06176_06208 : List CellEndpoint := [
  ⟨3716398,3985642⟩,
  ⟨3716316,3985565⟩,
  ⟨3716234,3985488⟩,
  ⟨3716152,3985411⟩,
  ⟨3716070,3985335⟩,
  ⟨3715988,3985258⟩,
  ⟨3715906,3985181⟩,
  ⟨3715824,3985104⟩,
  ⟨3715743,3985027⟩,
  ⟨3715661,3984951⟩,
  ⟨3715579,3984874⟩,
  ⟨3715497,3984797⟩,
  ⟨3715415,3984720⟩,
  ⟨3715333,3984644⟩,
  ⟨3715251,3984567⟩,
  ⟨3715169,3984490⟩,
  ⟨3715087,3984413⟩,
  ⟨3715006,3984337⟩,
  ⟨3714924,3984260⟩,
  ⟨3714842,3984183⟩,
  ⟨3714760,3984107⟩,
  ⟨3714678,3984030⟩,
  ⟨3714597,3983953⟩,
  ⟨3714515,3983877⟩,
  ⟨3714433,3983800⟩,
  ⟨3714351,3983723⟩,
  ⟨3714270,3983647⟩,
  ⟨3714188,3983570⟩,
  ⟨3714106,3983494⟩,
  ⟨3714025,3983417⟩,
  ⟨3713943,3983341⟩,
  ⟨3713861,3983264⟩
]

theorem screenA198400Block06176_06208 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06176 screenA198400Boundary06208 screenA198400Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6176 screenA198400Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06208_06240 : List CellEndpoint := [
  ⟨3713780,3983187⟩,
  ⟨3713698,3983111⟩,
  ⟨3713616,3983034⟩,
  ⟨3713535,3982958⟩,
  ⟨3713453,3982881⟩,
  ⟨3713372,3982805⟩,
  ⟨3713290,3982728⟩,
  ⟨3713208,3982652⟩,
  ⟨3713127,3982576⟩,
  ⟨3713045,3982499⟩,
  ⟨3712964,3982423⟩,
  ⟨3712882,3982346⟩,
  ⟨3712801,3982270⟩,
  ⟨3712719,3982193⟩,
  ⟨3712638,3982117⟩,
  ⟨3712556,3982041⟩,
  ⟨3712475,3981964⟩,
  ⟨3712393,3981888⟩,
  ⟨3712312,3981812⟩,
  ⟨3712230,3981735⟩,
  ⟨3712149,3981659⟩,
  ⟨3712068,3981583⟩,
  ⟨3711986,3981506⟩,
  ⟨3711905,3981430⟩,
  ⟨3711823,3981354⟩,
  ⟨3711742,3981278⟩,
  ⟨3711661,3981201⟩,
  ⟨3711579,3981125⟩,
  ⟨3711498,3981049⟩,
  ⟨3711417,3980973⟩,
  ⟨3711335,3980896⟩,
  ⟨3711254,3980820⟩
]

theorem screenA198400Block06208_06240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06208 screenA198400Boundary06240 screenA198400Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6208 screenA198400Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06240_06272 : List CellEndpoint := [
  ⟨3711173,3980744⟩,
  ⟨3711091,3980668⟩,
  ⟨3711010,3980592⟩,
  ⟨3710929,3980516⟩,
  ⟨3710848,3980439⟩,
  ⟨3710766,3980363⟩,
  ⟨3710685,3980287⟩,
  ⟨3710604,3980211⟩,
  ⟨3710523,3980135⟩,
  ⟨3710442,3980059⟩,
  ⟨3710360,3979983⟩,
  ⟨3710279,3979907⟩,
  ⟨3710198,3979831⟩,
  ⟨3710117,3979755⟩,
  ⟨3710036,3979679⟩,
  ⟨3709955,3979603⟩,
  ⟨3709874,3979527⟩,
  ⟨3709792,3979451⟩,
  ⟨3709711,3979375⟩,
  ⟨3709630,3979299⟩,
  ⟨3709549,3979223⟩,
  ⟨3709468,3979147⟩,
  ⟨3709387,3979071⟩,
  ⟨3709306,3978995⟩,
  ⟨3709225,3978919⟩,
  ⟨3709144,3978843⟩,
  ⟨3709063,3978767⟩,
  ⟨3708982,3978691⟩,
  ⟨3708901,3978615⟩,
  ⟨3708820,3978539⟩,
  ⟨3708739,3978464⟩,
  ⟨3708658,3978388⟩
]

theorem screenA198400Block06240_06272 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06240 screenA198400Boundary06272 screenA198400Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6240 screenA198400Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06272_06304 : List CellEndpoint := [
  ⟨3708577,3978312⟩,
  ⟨3708496,3978236⟩,
  ⟨3708416,3978160⟩,
  ⟨3708335,3978084⟩,
  ⟨3708254,3978009⟩,
  ⟨3708173,3977933⟩,
  ⟨3708092,3977857⟩,
  ⟨3708011,3977781⟩,
  ⟨3707930,3977705⟩,
  ⟨3707849,3977630⟩,
  ⟨3707769,3977554⟩,
  ⟨3707688,3977478⟩,
  ⟨3707607,3977403⟩,
  ⟨3707526,3977327⟩,
  ⟨3707445,3977251⟩,
  ⟨3707365,3977176⟩,
  ⟨3707284,3977100⟩,
  ⟨3707203,3977024⟩,
  ⟨3707122,3976949⟩,
  ⟨3707042,3976873⟩,
  ⟨3706961,3976797⟩,
  ⟨3706880,3976722⟩,
  ⟨3706800,3976646⟩,
  ⟨3706719,3976570⟩,
  ⟨3706638,3976495⟩,
  ⟨3706558,3976419⟩,
  ⟨3706477,3976344⟩,
  ⟨3706396,3976268⟩,
  ⟨3706316,3976193⟩,
  ⟨3706235,3976117⟩,
  ⟨3706154,3976042⟩,
  ⟨3706074,3975966⟩
]

theorem screenA198400Block06272_06304 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06272 screenA198400Boundary06304 screenA198400Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6272 screenA198400Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06304_06336 : List CellEndpoint := [
  ⟨3705993,3975891⟩,
  ⟨3705913,3975815⟩,
  ⟨3705832,3975740⟩,
  ⟨3705752,3975664⟩,
  ⟨3705671,3975589⟩,
  ⟨3705591,3975513⟩,
  ⟨3705510,3975438⟩,
  ⟨3705430,3975362⟩,
  ⟨3705349,3975287⟩,
  ⟨3705269,3975212⟩,
  ⟨3705188,3975136⟩,
  ⟨3705108,3975061⟩,
  ⟨3705027,3974986⟩,
  ⟨3704947,3974910⟩,
  ⟨3704866,3974835⟩,
  ⟨3704786,3974759⟩,
  ⟨3704706,3974684⟩,
  ⟨3704625,3974609⟩,
  ⟨3704545,3974534⟩,
  ⟨3704464,3974458⟩,
  ⟨3704384,3974383⟩,
  ⟨3704304,3974308⟩,
  ⟨3704223,3974232⟩,
  ⟨3704143,3974157⟩,
  ⟨3704063,3974082⟩,
  ⟨3703982,3974007⟩,
  ⟨3703902,3973931⟩,
  ⟨3703822,3973856⟩,
  ⟨3703742,3973781⟩,
  ⟨3703661,3973706⟩,
  ⟨3703581,3973631⟩,
  ⟨3703501,3973556⟩
]

theorem screenA198400Block06304_06336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06304 screenA198400Boundary06336 screenA198400Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6304 screenA198400Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06336_06368 : List CellEndpoint := [
  ⟨3703421,3973480⟩,
  ⟨3703340,3973405⟩,
  ⟨3703260,3973330⟩,
  ⟨3703180,3973255⟩,
  ⟨3703100,3973180⟩,
  ⟨3703020,3973105⟩,
  ⟨3702939,3973030⟩,
  ⟨3702859,3972955⟩,
  ⟨3702779,3972880⟩,
  ⟨3702699,3972804⟩,
  ⟨3702619,3972729⟩,
  ⟨3702539,3972654⟩,
  ⟨3702459,3972579⟩,
  ⟨3702379,3972504⟩,
  ⟨3702299,3972429⟩,
  ⟨3702219,3972354⟩,
  ⟨3702139,3972279⟩,
  ⟨3702058,3972204⟩,
  ⟨3701978,3972129⟩,
  ⟨3701898,3972054⟩,
  ⟨3701818,3971979⟩,
  ⟨3701738,3971905⟩,
  ⟨3701658,3971830⟩,
  ⟨3701578,3971755⟩,
  ⟨3701499,3971680⟩,
  ⟨3701419,3971605⟩,
  ⟨3701339,3971530⟩,
  ⟨3701259,3971455⟩,
  ⟨3701179,3971380⟩,
  ⟨3701099,3971305⟩,
  ⟨3701019,3971231⟩,
  ⟨3700939,3971156⟩
]

theorem screenA198400Block06336_06368 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06336 screenA198400Boundary06368 screenA198400Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6336 screenA198400Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06368_06400 : List CellEndpoint := [
  ⟨3700859,3971081⟩,
  ⟨3700779,3971006⟩,
  ⟨3700699,3970931⟩,
  ⟨3700620,3970857⟩,
  ⟨3700540,3970782⟩,
  ⟨3700460,3970707⟩,
  ⟨3700380,3970632⟩,
  ⟨3700300,3970558⟩,
  ⟨3700221,3970483⟩,
  ⟨3700141,3970408⟩,
  ⟨3700061,3970333⟩,
  ⟨3699981,3970259⟩,
  ⟨3699901,3970184⟩,
  ⟨3699822,3970109⟩,
  ⟨3699742,3970035⟩,
  ⟨3699662,3969960⟩,
  ⟨3699583,3969885⟩,
  ⟨3699503,3969811⟩,
  ⟨3699423,3969736⟩,
  ⟨3699343,3969661⟩,
  ⟨3699264,3969587⟩,
  ⟨3699184,3969512⟩,
  ⟨3699104,3969438⟩,
  ⟨3699025,3969363⟩,
  ⟨3698945,3969288⟩,
  ⟨3698866,3969214⟩,
  ⟨3698786,3969139⟩,
  ⟨3698706,3969065⟩,
  ⟨3698627,3968990⟩,
  ⟨3698547,3968916⟩,
  ⟨3698468,3968841⟩,
  ⟨3698388,3968767⟩
]

theorem screenA198400Block06368_06400 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06368 screenA198400Boundary06400 screenA198400Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6368 screenA198400Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06400_06432 : List CellEndpoint := [
  ⟨3698309,3968692⟩,
  ⟨3698229,3968618⟩,
  ⟨3698150,3968543⟩,
  ⟨3698070,3968469⟩,
  ⟨3697991,3968394⟩,
  ⟨3697911,3968320⟩,
  ⟨3697832,3968246⟩,
  ⟨3697752,3968171⟩,
  ⟨3697673,3968097⟩,
  ⟨3697593,3968022⟩,
  ⟨3697514,3967948⟩,
  ⟨3697434,3967874⟩,
  ⟨3697355,3967799⟩,
  ⟨3697276,3967725⟩,
  ⟨3697196,3967651⟩,
  ⟨3697117,3967576⟩,
  ⟨3697038,3967502⟩,
  ⟨3696958,3967428⟩,
  ⟨3696879,3967353⟩,
  ⟨3696800,3967279⟩,
  ⟨3696720,3967205⟩,
  ⟨3696641,3967130⟩,
  ⟨3696562,3967056⟩,
  ⟨3696482,3966982⟩,
  ⟨3696403,3966908⟩,
  ⟨3696324,3966834⟩,
  ⟨3696244,3966759⟩,
  ⟨3696165,3966685⟩,
  ⟨3696086,3966611⟩,
  ⟨3696007,3966537⟩,
  ⟨3695928,3966463⟩,
  ⟨3695848,3966388⟩
]

theorem screenA198400Block06400_06432 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06400 screenA198400Boundary06432 screenA198400Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6400 screenA198400Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06432_06464 : List CellEndpoint := [
  ⟨3695769,3966314⟩,
  ⟨3695690,3966240⟩,
  ⟨3695611,3966166⟩,
  ⟨3695532,3966092⟩,
  ⟨3695453,3966018⟩,
  ⟨3695373,3965944⟩,
  ⟨3695294,3965870⟩,
  ⟨3695215,3965795⟩,
  ⟨3695136,3965721⟩,
  ⟨3695057,3965647⟩,
  ⟨3694978,3965573⟩,
  ⟨3694899,3965499⟩,
  ⟨3694820,3965425⟩,
  ⟨3694741,3965351⟩,
  ⟨3694662,3965277⟩,
  ⟨3694583,3965203⟩,
  ⟨3694504,3965129⟩,
  ⟨3694425,3965055⟩,
  ⟨3694346,3964981⟩,
  ⟨3694267,3964907⟩,
  ⟨3694188,3964833⟩,
  ⟨3694109,3964759⟩,
  ⟨3694030,3964685⟩,
  ⟨3693951,3964612⟩,
  ⟨3693872,3964538⟩,
  ⟨3693793,3964464⟩,
  ⟨3693714,3964390⟩,
  ⟨3693635,3964316⟩,
  ⟨3693556,3964242⟩,
  ⟨3693477,3964168⟩,
  ⟨3693398,3964094⟩,
  ⟨3693320,3964021⟩
]

theorem screenA198400Block06432_06464 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06432 screenA198400Boundary06464 screenA198400Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6432 screenA198400Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06464_06496 : List CellEndpoint := [
  ⟨3693241,3963947⟩,
  ⟨3693162,3963873⟩,
  ⟨3693083,3963799⟩,
  ⟨3693004,3963725⟩,
  ⟨3692925,3963651⟩,
  ⟨3692847,3963578⟩,
  ⟨3692768,3963504⟩,
  ⟨3692689,3963430⟩,
  ⟨3692610,3963356⟩,
  ⟨3692532,3963283⟩,
  ⟨3692453,3963209⟩,
  ⟨3692374,3963135⟩,
  ⟨3692295,3963062⟩,
  ⟨3692217,3962988⟩,
  ⟨3692138,3962914⟩,
  ⟨3692059,3962841⟩,
  ⟨3691980,3962767⟩,
  ⟨3691902,3962693⟩,
  ⟨3691823,3962620⟩,
  ⟨3691744,3962546⟩,
  ⟨3691666,3962472⟩,
  ⟨3691587,3962399⟩,
  ⟨3691509,3962325⟩,
  ⟨3691430,3962251⟩,
  ⟨3691351,3962178⟩,
  ⟨3691273,3962104⟩,
  ⟨3691194,3962031⟩,
  ⟨3691116,3961957⟩,
  ⟨3691037,3961884⟩,
  ⟨3690958,3961810⟩,
  ⟨3690880,3961737⟩,
  ⟨3690801,3961663⟩
]

theorem screenA198400Block06464_06496 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06464 screenA198400Boundary06496 screenA198400Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6464 screenA198400Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06496_06528 : List CellEndpoint := [
  ⟨3690723,3961590⟩,
  ⟨3690644,3961516⟩,
  ⟨3690566,3961443⟩,
  ⟨3690487,3961369⟩,
  ⟨3690409,3961296⟩,
  ⟨3690330,3961222⟩,
  ⟨3690252,3961149⟩,
  ⟨3690173,3961075⟩,
  ⟨3690095,3961002⟩,
  ⟨3690017,3960929⟩,
  ⟨3689938,3960855⟩,
  ⟨3689860,3960782⟩,
  ⟨3689781,3960708⟩,
  ⟨3689703,3960635⟩,
  ⟨3689625,3960562⟩,
  ⟨3689546,3960488⟩,
  ⟨3689468,3960415⟩,
  ⟨3689390,3960342⟩,
  ⟨3689311,3960268⟩,
  ⟨3689233,3960195⟩,
  ⟨3689155,3960122⟩,
  ⟨3689076,3960048⟩,
  ⟨3688998,3959975⟩,
  ⟨3688920,3959902⟩,
  ⟨3688841,3959829⟩,
  ⟨3688763,3959755⟩,
  ⟨3688685,3959682⟩,
  ⟨3688607,3959609⟩,
  ⟨3688528,3959536⟩,
  ⟨3688450,3959462⟩,
  ⟨3688372,3959389⟩,
  ⟨3688294,3959316⟩
]

theorem screenA198400Block06496_06528 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06496 screenA198400Boundary06528 screenA198400Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6496 screenA198400Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06528_06560 : List CellEndpoint := [
  ⟨3688216,3959243⟩,
  ⟨3688137,3959170⟩,
  ⟨3688059,3959096⟩,
  ⟨3687981,3959023⟩,
  ⟨3687903,3958950⟩,
  ⟨3687825,3958877⟩,
  ⟨3687747,3958804⟩,
  ⟨3687669,3958731⟩,
  ⟨3687590,3958658⟩,
  ⟨3687512,3958585⟩,
  ⟨3687434,3958512⟩,
  ⟨3687356,3958438⟩,
  ⟨3687278,3958365⟩,
  ⟨3687200,3958292⟩,
  ⟨3687122,3958219⟩,
  ⟨3687044,3958146⟩,
  ⟨3686966,3958073⟩,
  ⟨3686888,3958000⟩,
  ⟨3686810,3957927⟩,
  ⟨3686732,3957854⟩,
  ⟨3686654,3957781⟩,
  ⟨3686576,3957708⟩,
  ⟨3686498,3957635⟩,
  ⟨3686420,3957562⟩,
  ⟨3686342,3957489⟩,
  ⟨3686264,3957417⟩,
  ⟨3686186,3957344⟩,
  ⟨3686108,3957271⟩,
  ⟨3686031,3957198⟩,
  ⟨3685953,3957125⟩,
  ⟨3685875,3957052⟩,
  ⟨3685797,3956979⟩
]

theorem screenA198400Block06528_06560 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06528 screenA198400Boundary06560 screenA198400Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6528 screenA198400Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06560_06592 : List CellEndpoint := [
  ⟨3685719,3956906⟩,
  ⟨3685641,3956833⟩,
  ⟨3685563,3956761⟩,
  ⟨3685486,3956688⟩,
  ⟨3685408,3956615⟩,
  ⟨3685330,3956542⟩,
  ⟨3685252,3956469⟩,
  ⟨3685174,3956397⟩,
  ⟨3685097,3956324⟩,
  ⟨3685019,3956251⟩,
  ⟨3684941,3956178⟩,
  ⟨3684863,3956105⟩,
  ⟨3684786,3956033⟩,
  ⟨3684708,3955960⟩,
  ⟨3684630,3955887⟩,
  ⟨3684552,3955815⟩,
  ⟨3684475,3955742⟩,
  ⟨3684397,3955669⟩,
  ⟨3684319,3955596⟩,
  ⟨3684242,3955524⟩,
  ⟨3684164,3955451⟩,
  ⟨3684086,3955378⟩,
  ⟨3684009,3955306⟩,
  ⟨3683931,3955233⟩,
  ⟨3683853,3955161⟩,
  ⟨3683776,3955088⟩,
  ⟨3683698,3955015⟩,
  ⟨3683621,3954943⟩,
  ⟨3683543,3954870⟩,
  ⟨3683465,3954798⟩,
  ⟨3683388,3954725⟩,
  ⟨3683310,3954652⟩
]

theorem screenA198400Block06560_06592 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06560 screenA198400Boundary06592 screenA198400Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6560 screenA198400Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06592_06624 : List CellEndpoint := [
  ⟨3683233,3954580⟩,
  ⟨3683155,3954507⟩,
  ⟨3683078,3954435⟩,
  ⟨3683000,3954362⟩,
  ⟨3682923,3954290⟩,
  ⟨3682845,3954217⟩,
  ⟨3682768,3954145⟩,
  ⟨3682690,3954072⟩,
  ⟨3682613,3954000⟩,
  ⟨3682535,3953927⟩,
  ⟨3682458,3953855⟩,
  ⟨3682381,3953782⟩,
  ⟨3682303,3953710⟩,
  ⟨3682226,3953638⟩,
  ⟨3682148,3953565⟩,
  ⟨3682071,3953493⟩,
  ⟨3681994,3953420⟩,
  ⟨3681916,3953348⟩,
  ⟨3681839,3953276⟩,
  ⟨3681762,3953203⟩,
  ⟨3681684,3953131⟩,
  ⟨3681607,3953059⟩,
  ⟨3681530,3952986⟩,
  ⟨3681452,3952914⟩,
  ⟨3681375,3952842⟩,
  ⟨3681298,3952769⟩,
  ⟨3681220,3952697⟩,
  ⟨3681143,3952625⟩,
  ⟨3681066,3952552⟩,
  ⟨3680989,3952480⟩,
  ⟨3680911,3952408⟩,
  ⟨3680834,3952336⟩
]

theorem screenA198400Block06592_06624 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06592 screenA198400Boundary06624 screenA198400Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6592 screenA198400Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06624_06656 : List CellEndpoint := [
  ⟨3680757,3952263⟩,
  ⟨3680680,3952191⟩,
  ⟨3680603,3952119⟩,
  ⟨3680525,3952047⟩,
  ⟨3680448,3951975⟩,
  ⟨3680371,3951902⟩,
  ⟨3680294,3951830⟩,
  ⟨3680217,3951758⟩,
  ⟨3680140,3951686⟩,
  ⟨3680063,3951614⟩,
  ⟨3679985,3951542⟩,
  ⟨3679908,3951470⟩,
  ⟨3679831,3951397⟩,
  ⟨3679754,3951325⟩,
  ⟨3679677,3951253⟩,
  ⟨3679600,3951181⟩,
  ⟨3679523,3951109⟩,
  ⟨3679446,3951037⟩,
  ⟨3679369,3950965⟩,
  ⟨3679292,3950893⟩,
  ⟨3679215,3950821⟩,
  ⟨3679138,3950749⟩,
  ⟨3679061,3950677⟩,
  ⟨3678984,3950605⟩,
  ⟨3678907,3950533⟩,
  ⟨3678830,3950461⟩,
  ⟨3678753,3950389⟩,
  ⟨3678676,3950317⟩,
  ⟨3678599,3950245⟩,
  ⟨3678522,3950173⟩,
  ⟨3678445,3950101⟩,
  ⟨3678368,3950029⟩
]

theorem screenA198400Block06624_06656 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06624 screenA198400Boundary06656 screenA198400Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 6624 screenA198400Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows06144_06208 : List CellEndpoint := screenA198400Rows06144_06176++screenA198400Rows06176_06208
theorem screenA198400Block06144_06208 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06144 screenA198400Boundary06208 screenA198400Rows06144_06208 :=
  screenA198400Block06144_06176.append screenA198400Block06176_06208

def screenA198400Rows06208_06272 : List CellEndpoint := screenA198400Rows06208_06240++screenA198400Rows06240_06272
theorem screenA198400Block06208_06272 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06208 screenA198400Boundary06272 screenA198400Rows06208_06272 :=
  screenA198400Block06208_06240.append screenA198400Block06240_06272

def screenA198400Rows06144_06272 : List CellEndpoint := screenA198400Rows06144_06208++screenA198400Rows06208_06272
theorem screenA198400Block06144_06272 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06144 screenA198400Boundary06272 screenA198400Rows06144_06272 :=
  screenA198400Block06144_06208.append screenA198400Block06208_06272

def screenA198400Rows06272_06336 : List CellEndpoint := screenA198400Rows06272_06304++screenA198400Rows06304_06336
theorem screenA198400Block06272_06336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06272 screenA198400Boundary06336 screenA198400Rows06272_06336 :=
  screenA198400Block06272_06304.append screenA198400Block06304_06336

def screenA198400Rows06336_06400 : List CellEndpoint := screenA198400Rows06336_06368++screenA198400Rows06368_06400
theorem screenA198400Block06336_06400 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06336 screenA198400Boundary06400 screenA198400Rows06336_06400 :=
  screenA198400Block06336_06368.append screenA198400Block06368_06400

def screenA198400Rows06272_06400 : List CellEndpoint := screenA198400Rows06272_06336++screenA198400Rows06336_06400
theorem screenA198400Block06272_06400 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06272 screenA198400Boundary06400 screenA198400Rows06272_06400 :=
  screenA198400Block06272_06336.append screenA198400Block06336_06400

def screenA198400Rows06144_06400 : List CellEndpoint := screenA198400Rows06144_06272++screenA198400Rows06272_06400
theorem screenA198400Block06144_06400 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06144 screenA198400Boundary06400 screenA198400Rows06144_06400 :=
  screenA198400Block06144_06272.append screenA198400Block06272_06400

def screenA198400Rows06400_06464 : List CellEndpoint := screenA198400Rows06400_06432++screenA198400Rows06432_06464
theorem screenA198400Block06400_06464 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06400 screenA198400Boundary06464 screenA198400Rows06400_06464 :=
  screenA198400Block06400_06432.append screenA198400Block06432_06464

def screenA198400Rows06464_06528 : List CellEndpoint := screenA198400Rows06464_06496++screenA198400Rows06496_06528
theorem screenA198400Block06464_06528 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06464 screenA198400Boundary06528 screenA198400Rows06464_06528 :=
  screenA198400Block06464_06496.append screenA198400Block06496_06528

def screenA198400Rows06400_06528 : List CellEndpoint := screenA198400Rows06400_06464++screenA198400Rows06464_06528
theorem screenA198400Block06400_06528 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06400 screenA198400Boundary06528 screenA198400Rows06400_06528 :=
  screenA198400Block06400_06464.append screenA198400Block06464_06528

def screenA198400Rows06528_06592 : List CellEndpoint := screenA198400Rows06528_06560++screenA198400Rows06560_06592
theorem screenA198400Block06528_06592 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06528 screenA198400Boundary06592 screenA198400Rows06528_06592 :=
  screenA198400Block06528_06560.append screenA198400Block06560_06592

def screenA198400Rows06592_06656 : List CellEndpoint := screenA198400Rows06592_06624++screenA198400Rows06624_06656
theorem screenA198400Block06592_06656 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06592 screenA198400Boundary06656 screenA198400Rows06592_06656 :=
  screenA198400Block06592_06624.append screenA198400Block06624_06656

def screenA198400Rows06528_06656 : List CellEndpoint := screenA198400Rows06528_06592++screenA198400Rows06592_06656
theorem screenA198400Block06528_06656 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06528 screenA198400Boundary06656 screenA198400Rows06528_06656 :=
  screenA198400Block06528_06592.append screenA198400Block06592_06656

def screenA198400Rows06400_06656 : List CellEndpoint := screenA198400Rows06400_06528++screenA198400Rows06528_06656
theorem screenA198400Block06400_06656 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06400 screenA198400Boundary06656 screenA198400Rows06400_06656 :=
  screenA198400Block06400_06528.append screenA198400Block06528_06656

def screenA198400Rows06144_06656 : List CellEndpoint := screenA198400Rows06144_06400++screenA198400Rows06400_06656
theorem screenA198400Block06144_06656 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06144 screenA198400Boundary06656 screenA198400Rows06144_06656 :=
  screenA198400Block06144_06400.append screenA198400Block06400_06656

end V8.RealModel.ScreenGrid
