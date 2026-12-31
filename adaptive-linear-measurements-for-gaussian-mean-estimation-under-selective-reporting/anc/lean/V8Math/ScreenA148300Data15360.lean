import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows15360_15392 : List CellEndpoint := [
  ⟨3124767,3448545⟩,
  ⟨3124726,3448510⟩,
  ⟨3124685,3448475⟩,
  ⟨3124644,3448440⟩,
  ⟨3124603,3448405⟩,
  ⟨3124562,3448369⟩,
  ⟨3124521,3448334⟩,
  ⟨3124481,3448299⟩,
  ⟨3124440,3448264⟩,
  ⟨3124399,3448229⟩,
  ⟨3124358,3448194⟩,
  ⟨3124317,3448159⟩,
  ⟨3124276,3448123⟩,
  ⟨3124235,3448088⟩,
  ⟨3124194,3448053⟩,
  ⟨3124154,3448018⟩,
  ⟨3124113,3447983⟩,
  ⟨3124072,3447948⟩,
  ⟨3124031,3447913⟩,
  ⟨3123990,3447877⟩,
  ⟨3123949,3447842⟩,
  ⟨3123908,3447807⟩,
  ⟨3123868,3447772⟩,
  ⟨3123827,3447737⟩,
  ⟨3123786,3447702⟩,
  ⟨3123745,3447667⟩,
  ⟨3123704,3447632⟩,
  ⟨3123663,3447597⟩,
  ⟨3123623,3447561⟩,
  ⟨3123582,3447526⟩,
  ⟨3123541,3447491⟩,
  ⟨3123500,3447456⟩
]

theorem screenA148300Block15360_15392 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15360 screenA148300Boundary15392 screenA148300Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15360 screenA148300Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15392_15424 : List CellEndpoint := [
  ⟨3123459,3447421⟩,
  ⟨3123418,3447386⟩,
  ⟨3123378,3447351⟩,
  ⟨3123337,3447316⟩,
  ⟨3123296,3447281⟩,
  ⟨3123255,3447246⟩,
  ⟨3123214,3447210⟩,
  ⟨3123173,3447175⟩,
  ⟨3123133,3447140⟩,
  ⟨3123092,3447105⟩,
  ⟨3123051,3447070⟩,
  ⟨3123010,3447035⟩,
  ⟨3122969,3447000⟩,
  ⟨3122929,3446965⟩,
  ⟨3122888,3446930⟩,
  ⟨3122847,3446895⟩,
  ⟨3122806,3446860⟩,
  ⟨3122765,3446825⟩,
  ⟨3122725,3446789⟩,
  ⟨3122684,3446754⟩,
  ⟨3122643,3446719⟩,
  ⟨3122602,3446684⟩,
  ⟨3122561,3446649⟩,
  ⟨3122521,3446614⟩,
  ⟨3122480,3446579⟩,
  ⟨3122439,3446544⟩,
  ⟨3122398,3446509⟩,
  ⟨3122358,3446474⟩,
  ⟨3122317,3446439⟩,
  ⟨3122276,3446404⟩,
  ⟨3122235,3446369⟩,
  ⟨3122194,3446334⟩
]

theorem screenA148300Block15392_15424 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15392 screenA148300Boundary15424 screenA148300Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15392 screenA148300Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15424_15456 : List CellEndpoint := [
  ⟨3122154,3446299⟩,
  ⟨3122113,3446264⟩,
  ⟨3122072,3446229⟩,
  ⟨3122031,3446194⟩,
  ⟨3121991,3446159⟩,
  ⟨3121950,3446124⟩,
  ⟨3121909,3446089⟩,
  ⟨3121868,3446054⟩,
  ⟨3121828,3446019⟩,
  ⟨3121787,3445983⟩,
  ⟨3121746,3445948⟩,
  ⟨3121705,3445913⟩,
  ⟨3121665,3445878⟩,
  ⟨3121624,3445843⟩,
  ⟨3121583,3445808⟩,
  ⟨3121542,3445773⟩,
  ⟨3121502,3445738⟩,
  ⟨3121461,3445703⟩,
  ⟨3121420,3445668⟩,
  ⟨3121379,3445633⟩,
  ⟨3121339,3445598⟩,
  ⟨3121298,3445563⟩,
  ⟨3121257,3445528⟩,
  ⟨3121217,3445493⟩,
  ⟨3121176,3445458⟩,
  ⟨3121135,3445423⟩,
  ⟨3121094,3445388⟩,
  ⟨3121054,3445353⟩,
  ⟨3121013,3445318⟩,
  ⟨3120972,3445283⟩,
  ⟨3120932,3445249⟩,
  ⟨3120891,3445214⟩
]

theorem screenA148300Block15424_15456 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15424 screenA148300Boundary15456 screenA148300Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15424 screenA148300Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15456_15488 : List CellEndpoint := [
  ⟨3120850,3445179⟩,
  ⟨3120809,3445144⟩,
  ⟨3120769,3445109⟩,
  ⟨3120728,3445074⟩,
  ⟨3120687,3445039⟩,
  ⟨3120647,3445004⟩,
  ⟨3120606,3444969⟩,
  ⟨3120565,3444934⟩,
  ⟨3120525,3444899⟩,
  ⟨3120484,3444864⟩,
  ⟨3120443,3444829⟩,
  ⟨3120402,3444794⟩,
  ⟨3120362,3444759⟩,
  ⟨3120321,3444724⟩,
  ⟨3120280,3444689⟩,
  ⟨3120240,3444654⟩,
  ⟨3120199,3444619⟩,
  ⟨3120158,3444584⟩,
  ⟨3120118,3444549⟩,
  ⟨3120077,3444514⟩,
  ⟨3120036,3444479⟩,
  ⟨3119996,3444444⟩,
  ⟨3119955,3444410⟩,
  ⟨3119914,3444375⟩,
  ⟨3119874,3444340⟩,
  ⟨3119833,3444305⟩,
  ⟨3119792,3444270⟩,
  ⟨3119752,3444235⟩,
  ⟨3119711,3444200⟩,
  ⟨3119670,3444165⟩,
  ⟨3119630,3444130⟩,
  ⟨3119589,3444095⟩
]

theorem screenA148300Block15456_15488 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15456 screenA148300Boundary15488 screenA148300Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15456 screenA148300Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15488_15520 : List CellEndpoint := [
  ⟨3119548,3444060⟩,
  ⟨3119508,3444025⟩,
  ⟨3119467,3443991⟩,
  ⟨3119427,3443956⟩,
  ⟨3119386,3443921⟩,
  ⟨3119345,3443886⟩,
  ⟨3119305,3443851⟩,
  ⟨3119264,3443816⟩,
  ⟨3119223,3443781⟩,
  ⟨3119183,3443746⟩,
  ⟨3119142,3443711⟩,
  ⟨3119101,3443676⟩,
  ⟨3119061,3443642⟩,
  ⟨3119020,3443607⟩,
  ⟨3118980,3443572⟩,
  ⟨3118939,3443537⟩,
  ⟨3118898,3443502⟩,
  ⟨3118858,3443467⟩,
  ⟨3118817,3443432⟩,
  ⟨3118777,3443397⟩,
  ⟨3118736,3443362⟩,
  ⟨3118695,3443328⟩,
  ⟨3118655,3443293⟩,
  ⟨3118614,3443258⟩,
  ⟨3118574,3443223⟩,
  ⟨3118533,3443188⟩,
  ⟨3118492,3443153⟩,
  ⟨3118452,3443118⟩,
  ⟨3118411,3443084⟩,
  ⟨3118371,3443049⟩,
  ⟨3118330,3443014⟩,
  ⟨3118289,3442979⟩
]

theorem screenA148300Block15488_15520 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15488 screenA148300Boundary15520 screenA148300Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15488 screenA148300Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15520_15552 : List CellEndpoint := [
  ⟨3118249,3442944⟩,
  ⟨3118208,3442909⟩,
  ⟨3118168,3442874⟩,
  ⟨3118127,3442840⟩,
  ⟨3118086,3442805⟩,
  ⟨3118046,3442770⟩,
  ⟨3118005,3442735⟩,
  ⟨3117965,3442700⟩,
  ⟨3117924,3442665⟩,
  ⟨3117884,3442631⟩,
  ⟨3117843,3442596⟩,
  ⟨3117802,3442561⟩,
  ⟨3117762,3442526⟩,
  ⟨3117721,3442491⟩,
  ⟨3117681,3442456⟩,
  ⟨3117640,3442422⟩,
  ⟨3117600,3442387⟩,
  ⟨3117559,3442352⟩,
  ⟨3117518,3442317⟩,
  ⟨3117478,3442282⟩,
  ⟨3117437,3442247⟩,
  ⟨3117397,3442213⟩,
  ⟨3117356,3442178⟩,
  ⟨3117316,3442143⟩,
  ⟨3117275,3442108⟩,
  ⟨3117235,3442073⟩,
  ⟨3117194,3442039⟩,
  ⟨3117154,3442004⟩,
  ⟨3117113,3441969⟩,
  ⟨3117072,3441934⟩,
  ⟨3117032,3441899⟩,
  ⟨3116991,3441865⟩
]

theorem screenA148300Block15520_15552 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15520 screenA148300Boundary15552 screenA148300Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15520 screenA148300Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15552_15584 : List CellEndpoint := [
  ⟨3116951,3441830⟩,
  ⟨3116910,3441795⟩,
  ⟨3116870,3441760⟩,
  ⟨3116829,3441726⟩,
  ⟨3116789,3441691⟩,
  ⟨3116748,3441656⟩,
  ⟨3116708,3441621⟩,
  ⟨3116667,3441586⟩,
  ⟨3116627,3441552⟩,
  ⟨3116586,3441517⟩,
  ⟨3116546,3441482⟩,
  ⟨3116505,3441447⟩,
  ⟨3116465,3441413⟩,
  ⟨3116424,3441378⟩,
  ⟨3116384,3441343⟩,
  ⟨3116343,3441308⟩,
  ⟨3116303,3441273⟩,
  ⟨3116262,3441239⟩,
  ⟨3116222,3441204⟩,
  ⟨3116181,3441169⟩,
  ⟨3116141,3441134⟩,
  ⟨3116100,3441100⟩,
  ⟨3116060,3441065⟩,
  ⟨3116019,3441030⟩,
  ⟨3115979,3440995⟩,
  ⟨3115938,3440961⟩,
  ⟨3115898,3440926⟩,
  ⟨3115857,3440891⟩,
  ⟨3115817,3440857⟩,
  ⟨3115776,3440822⟩,
  ⟨3115736,3440787⟩,
  ⟨3115695,3440752⟩
]

theorem screenA148300Block15552_15584 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15552 screenA148300Boundary15584 screenA148300Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15552 screenA148300Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15584_15616 : List CellEndpoint := [
  ⟨3115655,3440718⟩,
  ⟨3115614,3440683⟩,
  ⟨3115574,3440648⟩,
  ⟨3115534,3440613⟩,
  ⟨3115493,3440579⟩,
  ⟨3115453,3440544⟩,
  ⟨3115412,3440509⟩,
  ⟨3115372,3440475⟩,
  ⟨3115331,3440440⟩,
  ⟨3115291,3440405⟩,
  ⟨3115250,3440370⟩,
  ⟨3115210,3440336⟩,
  ⟨3115169,3440301⟩,
  ⟨3115129,3440266⟩,
  ⟨3115089,3440232⟩,
  ⟨3115048,3440197⟩,
  ⟨3115008,3440162⟩,
  ⟨3114967,3440128⟩,
  ⟨3114927,3440093⟩,
  ⟨3114886,3440058⟩,
  ⟨3114846,3440023⟩,
  ⟨3114805,3439989⟩,
  ⟨3114765,3439954⟩,
  ⟨3114725,3439919⟩,
  ⟨3114684,3439885⟩,
  ⟨3114644,3439850⟩,
  ⟨3114603,3439815⟩,
  ⟨3114563,3439781⟩,
  ⟨3114522,3439746⟩,
  ⟨3114482,3439711⟩,
  ⟨3114442,3439677⟩,
  ⟨3114401,3439642⟩
]

theorem screenA148300Block15584_15616 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15584 screenA148300Boundary15616 screenA148300Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15584 screenA148300Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15616_15648 : List CellEndpoint := [
  ⟨3114361,3439607⟩,
  ⟨3114320,3439573⟩,
  ⟨3114280,3439538⟩,
  ⟨3114240,3439503⟩,
  ⟨3114199,3439469⟩,
  ⟨3114159,3439434⟩,
  ⟨3114118,3439399⟩,
  ⟨3114078,3439365⟩,
  ⟨3114038,3439330⟩,
  ⟨3113997,3439295⟩,
  ⟨3113957,3439261⟩,
  ⟨3113916,3439226⟩,
  ⟨3113876,3439191⟩,
  ⟨3113836,3439157⟩,
  ⟨3113795,3439122⟩,
  ⟨3113755,3439088⟩,
  ⟨3113714,3439053⟩,
  ⟨3113674,3439018⟩,
  ⟨3113634,3438984⟩,
  ⟨3113593,3438949⟩,
  ⟨3113553,3438914⟩,
  ⟨3113513,3438880⟩,
  ⟨3113472,3438845⟩,
  ⟨3113432,3438810⟩,
  ⟨3113391,3438776⟩,
  ⟨3113351,3438741⟩,
  ⟨3113311,3438707⟩,
  ⟨3113270,3438672⟩,
  ⟨3113230,3438637⟩,
  ⟨3113190,3438603⟩,
  ⟨3113149,3438568⟩,
  ⟨3113109,3438534⟩
]

theorem screenA148300Block15616_15648 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15616 screenA148300Boundary15648 screenA148300Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15616 screenA148300Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15648_15680 : List CellEndpoint := [
  ⟨3113069,3438499⟩,
  ⟨3113028,3438464⟩,
  ⟨3112988,3438430⟩,
  ⟨3112948,3438395⟩,
  ⟨3112907,3438361⟩,
  ⟨3112867,3438326⟩,
  ⟨3112827,3438291⟩,
  ⟨3112786,3438257⟩,
  ⟨3112746,3438222⟩,
  ⟨3112706,3438188⟩,
  ⟨3112665,3438153⟩,
  ⟨3112625,3438118⟩,
  ⟨3112585,3438084⟩,
  ⟨3112544,3438049⟩,
  ⟨3112504,3438015⟩,
  ⟨3112464,3437980⟩,
  ⟨3112423,3437946⟩,
  ⟨3112383,3437911⟩,
  ⟨3112343,3437876⟩,
  ⟨3112302,3437842⟩,
  ⟨3112262,3437807⟩,
  ⟨3112222,3437773⟩,
  ⟨3112181,3437738⟩,
  ⟨3112141,3437704⟩,
  ⟨3112101,3437669⟩,
  ⟨3112060,3437634⟩,
  ⟨3112020,3437600⟩,
  ⟨3111980,3437565⟩,
  ⟨3111940,3437531⟩,
  ⟨3111899,3437496⟩,
  ⟨3111859,3437462⟩,
  ⟨3111819,3437427⟩
]

theorem screenA148300Block15648_15680 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15648 screenA148300Boundary15680 screenA148300Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15648 screenA148300Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15680_15712 : List CellEndpoint := [
  ⟨3111778,3437393⟩,
  ⟨3111738,3437358⟩,
  ⟨3111698,3437323⟩,
  ⟨3111658,3437289⟩,
  ⟨3111617,3437254⟩,
  ⟨3111577,3437220⟩,
  ⟨3111537,3437185⟩,
  ⟨3111496,3437151⟩,
  ⟨3111456,3437116⟩,
  ⟨3111416,3437082⟩,
  ⟨3111376,3437047⟩,
  ⟨3111335,3437013⟩,
  ⟨3111295,3436978⟩,
  ⟨3111255,3436944⟩,
  ⟨3111215,3436909⟩,
  ⟨3111174,3436875⟩,
  ⟨3111134,3436840⟩,
  ⟨3111094,3436806⟩,
  ⟨3111053,3436771⟩,
  ⟨3111013,3436737⟩,
  ⟨3110973,3436702⟩,
  ⟨3110933,3436668⟩,
  ⟨3110892,3436633⟩,
  ⟨3110852,3436599⟩,
  ⟨3110812,3436564⟩,
  ⟨3110772,3436530⟩,
  ⟨3110731,3436495⟩,
  ⟨3110691,3436461⟩,
  ⟨3110651,3436426⟩,
  ⟨3110611,3436392⟩,
  ⟨3110570,3436357⟩,
  ⟨3110530,3436323⟩
]

theorem screenA148300Block15680_15712 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15680 screenA148300Boundary15712 screenA148300Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15680 screenA148300Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15712_15744 : List CellEndpoint := [
  ⟨3110490,3436288⟩,
  ⟨3110450,3436254⟩,
  ⟨3110410,3436219⟩,
  ⟨3110369,3436185⟩,
  ⟨3110329,3436150⟩,
  ⟨3110289,3436116⟩,
  ⟨3110249,3436081⟩,
  ⟨3110208,3436047⟩,
  ⟨3110168,3436012⟩,
  ⟨3110128,3435978⟩,
  ⟨3110088,3435943⟩,
  ⟨3110047,3435909⟩,
  ⟨3110007,3435874⟩,
  ⟨3109967,3435840⟩,
  ⟨3109927,3435806⟩,
  ⟨3109887,3435771⟩,
  ⟨3109846,3435737⟩,
  ⟨3109806,3435702⟩,
  ⟨3109766,3435668⟩,
  ⟨3109726,3435633⟩,
  ⟨3109686,3435599⟩,
  ⟨3109645,3435564⟩,
  ⟨3109605,3435530⟩,
  ⟨3109565,3435495⟩,
  ⟨3109525,3435461⟩,
  ⟨3109485,3435427⟩,
  ⟨3109444,3435392⟩,
  ⟨3109404,3435358⟩,
  ⟨3109364,3435323⟩,
  ⟨3109324,3435289⟩,
  ⟨3109284,3435254⟩,
  ⟨3109243,3435220⟩
]

theorem screenA148300Block15712_15744 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15712 screenA148300Boundary15744 screenA148300Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15712 screenA148300Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15744_15776 : List CellEndpoint := [
  ⟨3109203,3435186⟩,
  ⟨3109163,3435151⟩,
  ⟨3109123,3435117⟩,
  ⟨3109083,3435082⟩,
  ⟨3109043,3435048⟩,
  ⟨3109002,3435014⟩,
  ⟨3108962,3434979⟩,
  ⟨3108922,3434945⟩,
  ⟨3108882,3434910⟩,
  ⟨3108842,3434876⟩,
  ⟨3108802,3434841⟩,
  ⟨3108761,3434807⟩,
  ⟨3108721,3434773⟩,
  ⟨3108681,3434738⟩,
  ⟨3108641,3434704⟩,
  ⟨3108601,3434669⟩,
  ⟨3108561,3434635⟩,
  ⟨3108521,3434601⟩,
  ⟨3108480,3434566⟩,
  ⟨3108440,3434532⟩,
  ⟨3108400,3434498⟩,
  ⟨3108360,3434463⟩,
  ⟨3108320,3434429⟩,
  ⟨3108280,3434394⟩,
  ⟨3108240,3434360⟩,
  ⟨3108199,3434326⟩,
  ⟨3108159,3434291⟩,
  ⟨3108119,3434257⟩,
  ⟨3108079,3434222⟩,
  ⟨3108039,3434188⟩,
  ⟨3107999,3434154⟩,
  ⟨3107959,3434119⟩
]

theorem screenA148300Block15744_15776 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15744 screenA148300Boundary15776 screenA148300Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15744 screenA148300Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15776_15808 : List CellEndpoint := [
  ⟨3107919,3434085⟩,
  ⟨3107878,3434051⟩,
  ⟨3107838,3434016⟩,
  ⟨3107798,3433982⟩,
  ⟨3107758,3433948⟩,
  ⟨3107718,3433913⟩,
  ⟨3107678,3433879⟩,
  ⟨3107638,3433845⟩,
  ⟨3107598,3433810⟩,
  ⟨3107558,3433776⟩,
  ⟨3107517,3433741⟩,
  ⟨3107477,3433707⟩,
  ⟨3107437,3433673⟩,
  ⟨3107397,3433638⟩,
  ⟨3107357,3433604⟩,
  ⟨3107317,3433570⟩,
  ⟨3107277,3433535⟩,
  ⟨3107237,3433501⟩,
  ⟨3107197,3433467⟩,
  ⟨3107157,3433432⟩,
  ⟨3107117,3433398⟩,
  ⟨3107076,3433364⟩,
  ⟨3107036,3433329⟩,
  ⟨3106996,3433295⟩,
  ⟨3106956,3433261⟩,
  ⟨3106916,3433227⟩,
  ⟨3106876,3433192⟩,
  ⟨3106836,3433158⟩,
  ⟨3106796,3433124⟩,
  ⟨3106756,3433089⟩,
  ⟨3106716,3433055⟩,
  ⟨3106676,3433021⟩
]

theorem screenA148300Block15776_15808 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15776 screenA148300Boundary15808 screenA148300Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15776 screenA148300Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15808_15840 : List CellEndpoint := [
  ⟨3106636,3432986⟩,
  ⟨3106596,3432952⟩,
  ⟨3106556,3432918⟩,
  ⟨3106516,3432883⟩,
  ⟨3106475,3432849⟩,
  ⟨3106435,3432815⟩,
  ⟨3106395,3432781⟩,
  ⟨3106355,3432746⟩,
  ⟨3106315,3432712⟩,
  ⟨3106275,3432678⟩,
  ⟨3106235,3432643⟩,
  ⟨3106195,3432609⟩,
  ⟨3106155,3432575⟩,
  ⟨3106115,3432541⟩,
  ⟨3106075,3432506⟩,
  ⟨3106035,3432472⟩,
  ⟨3105995,3432438⟩,
  ⟨3105955,3432403⟩,
  ⟨3105915,3432369⟩,
  ⟨3105875,3432335⟩,
  ⟨3105835,3432301⟩,
  ⟨3105795,3432266⟩,
  ⟨3105755,3432232⟩,
  ⟨3105715,3432198⟩,
  ⟨3105675,3432164⟩,
  ⟨3105635,3432129⟩,
  ⟨3105595,3432095⟩,
  ⟨3105555,3432061⟩,
  ⟨3105515,3432027⟩,
  ⟨3105475,3431992⟩,
  ⟨3105435,3431958⟩,
  ⟨3105395,3431924⟩
]

theorem screenA148300Block15808_15840 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15808 screenA148300Boundary15840 screenA148300Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15808 screenA148300Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15840_15872 : List CellEndpoint := [
  ⟨3105355,3431890⟩,
  ⟨3105315,3431855⟩,
  ⟨3105275,3431821⟩,
  ⟨3105235,3431787⟩,
  ⟨3105195,3431753⟩,
  ⟨3105155,3431718⟩,
  ⟨3105115,3431684⟩,
  ⟨3105075,3431650⟩,
  ⟨3105035,3431616⟩,
  ⟨3104995,3431582⟩,
  ⟨3104955,3431547⟩,
  ⟨3104915,3431513⟩,
  ⟨3104875,3431479⟩,
  ⟨3104835,3431445⟩,
  ⟨3104795,3431410⟩,
  ⟨3104755,3431376⟩,
  ⟨3104715,3431342⟩,
  ⟨3104675,3431308⟩,
  ⟨3104635,3431274⟩,
  ⟨3104595,3431239⟩,
  ⟨3104555,3431205⟩,
  ⟨3104515,3431171⟩,
  ⟨3104475,3431137⟩,
  ⟨3104435,3431103⟩,
  ⟨3104395,3431068⟩,
  ⟨3104355,3431034⟩,
  ⟨3104315,3431000⟩,
  ⟨3104275,3430966⟩,
  ⟨3104235,3430932⟩,
  ⟨3104195,3430897⟩,
  ⟨3104155,3430863⟩,
  ⟨3104115,3430829⟩
]

theorem screenA148300Block15840_15872 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15840 screenA148300Boundary15872 screenA148300Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 15840 screenA148300Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows15360_15424 : List CellEndpoint := screenA148300Rows15360_15392++screenA148300Rows15392_15424
theorem screenA148300Block15360_15424 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15360 screenA148300Boundary15424 screenA148300Rows15360_15424 :=
  screenA148300Block15360_15392.append screenA148300Block15392_15424

def screenA148300Rows15424_15488 : List CellEndpoint := screenA148300Rows15424_15456++screenA148300Rows15456_15488
theorem screenA148300Block15424_15488 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15424 screenA148300Boundary15488 screenA148300Rows15424_15488 :=
  screenA148300Block15424_15456.append screenA148300Block15456_15488

def screenA148300Rows15360_15488 : List CellEndpoint := screenA148300Rows15360_15424++screenA148300Rows15424_15488
theorem screenA148300Block15360_15488 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15360 screenA148300Boundary15488 screenA148300Rows15360_15488 :=
  screenA148300Block15360_15424.append screenA148300Block15424_15488

def screenA148300Rows15488_15552 : List CellEndpoint := screenA148300Rows15488_15520++screenA148300Rows15520_15552
theorem screenA148300Block15488_15552 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15488 screenA148300Boundary15552 screenA148300Rows15488_15552 :=
  screenA148300Block15488_15520.append screenA148300Block15520_15552

def screenA148300Rows15552_15616 : List CellEndpoint := screenA148300Rows15552_15584++screenA148300Rows15584_15616
theorem screenA148300Block15552_15616 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15552 screenA148300Boundary15616 screenA148300Rows15552_15616 :=
  screenA148300Block15552_15584.append screenA148300Block15584_15616

def screenA148300Rows15488_15616 : List CellEndpoint := screenA148300Rows15488_15552++screenA148300Rows15552_15616
theorem screenA148300Block15488_15616 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15488 screenA148300Boundary15616 screenA148300Rows15488_15616 :=
  screenA148300Block15488_15552.append screenA148300Block15552_15616

def screenA148300Rows15360_15616 : List CellEndpoint := screenA148300Rows15360_15488++screenA148300Rows15488_15616
theorem screenA148300Block15360_15616 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15360 screenA148300Boundary15616 screenA148300Rows15360_15616 :=
  screenA148300Block15360_15488.append screenA148300Block15488_15616

def screenA148300Rows15616_15680 : List CellEndpoint := screenA148300Rows15616_15648++screenA148300Rows15648_15680
theorem screenA148300Block15616_15680 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15616 screenA148300Boundary15680 screenA148300Rows15616_15680 :=
  screenA148300Block15616_15648.append screenA148300Block15648_15680

def screenA148300Rows15680_15744 : List CellEndpoint := screenA148300Rows15680_15712++screenA148300Rows15712_15744
theorem screenA148300Block15680_15744 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15680 screenA148300Boundary15744 screenA148300Rows15680_15744 :=
  screenA148300Block15680_15712.append screenA148300Block15712_15744

def screenA148300Rows15616_15744 : List CellEndpoint := screenA148300Rows15616_15680++screenA148300Rows15680_15744
theorem screenA148300Block15616_15744 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15616 screenA148300Boundary15744 screenA148300Rows15616_15744 :=
  screenA148300Block15616_15680.append screenA148300Block15680_15744

def screenA148300Rows15744_15808 : List CellEndpoint := screenA148300Rows15744_15776++screenA148300Rows15776_15808
theorem screenA148300Block15744_15808 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15744 screenA148300Boundary15808 screenA148300Rows15744_15808 :=
  screenA148300Block15744_15776.append screenA148300Block15776_15808

def screenA148300Rows15808_15872 : List CellEndpoint := screenA148300Rows15808_15840++screenA148300Rows15840_15872
theorem screenA148300Block15808_15872 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15808 screenA148300Boundary15872 screenA148300Rows15808_15872 :=
  screenA148300Block15808_15840.append screenA148300Block15840_15872

def screenA148300Rows15744_15872 : List CellEndpoint := screenA148300Rows15744_15808++screenA148300Rows15808_15872
theorem screenA148300Block15744_15872 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15744 screenA148300Boundary15872 screenA148300Rows15744_15872 :=
  screenA148300Block15744_15808.append screenA148300Block15808_15872

def screenA148300Rows15616_15872 : List CellEndpoint := screenA148300Rows15616_15744++screenA148300Rows15744_15872
theorem screenA148300Block15616_15872 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15616 screenA148300Boundary15872 screenA148300Rows15616_15872 :=
  screenA148300Block15616_15744.append screenA148300Block15744_15872

def screenA148300Rows15360_15872 : List CellEndpoint := screenA148300Rows15360_15616++screenA148300Rows15616_15872
theorem screenA148300Block15360_15872 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15360 screenA148300Boundary15872 screenA148300Rows15360_15872 :=
  screenA148300Block15360_15616.append screenA148300Block15616_15872

end V8.RealModel.ScreenGrid
