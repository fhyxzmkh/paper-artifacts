import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows11264_11296 : List CellEndpoint := [
  ⟨3695638,3968223⟩,
  ⟨3695592,3968180⟩,
  ⟨3695546,3968138⟩,
  ⟨3695500,3968096⟩,
  ⟨3695453,3968053⟩,
  ⟨3695407,3968011⟩,
  ⟨3695361,3967969⟩,
  ⟨3695315,3967927⟩,
  ⟨3695269,3967884⟩,
  ⟨3695223,3967842⟩,
  ⟨3695177,3967800⟩,
  ⟨3695131,3967757⟩,
  ⟨3695085,3967715⟩,
  ⟨3695039,3967673⟩,
  ⟨3694993,3967631⟩,
  ⟨3694947,3967588⟩,
  ⟨3694901,3967546⟩,
  ⟨3694855,3967504⟩,
  ⟨3694809,3967461⟩,
  ⟨3694763,3967419⟩,
  ⟨3694716,3967377⟩,
  ⟨3694670,3967335⟩,
  ⟨3694624,3967292⟩,
  ⟨3694578,3967250⟩,
  ⟨3694532,3967208⟩,
  ⟨3694486,3967166⟩,
  ⟨3694440,3967123⟩,
  ⟨3694394,3967081⟩,
  ⟨3694348,3967039⟩,
  ⟨3694302,3966997⟩,
  ⟨3694256,3966955⟩,
  ⟨3694210,3966912⟩
]

theorem screenB577900Block11264_11296 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11264 screenB577900Boundary11296 screenB577900Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11264 screenB577900Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11296_11328 : List CellEndpoint := [
  ⟨3694164,3966870⟩,
  ⟨3694118,3966828⟩,
  ⟨3694072,3966786⟩,
  ⟨3694026,3966743⟩,
  ⟨3693980,3966701⟩,
  ⟨3693934,3966659⟩,
  ⟨3693889,3966617⟩,
  ⟨3693843,3966575⟩,
  ⟨3693797,3966532⟩,
  ⟨3693751,3966490⟩,
  ⟨3693705,3966448⟩,
  ⟨3693659,3966406⟩,
  ⟨3693613,3966364⟩,
  ⟨3693567,3966322⟩,
  ⟨3693521,3966279⟩,
  ⟨3693475,3966237⟩,
  ⟨3693429,3966195⟩,
  ⟨3693383,3966153⟩,
  ⟨3693337,3966111⟩,
  ⟨3693291,3966069⟩,
  ⟨3693245,3966026⟩,
  ⟨3693199,3965984⟩,
  ⟨3693153,3965942⟩,
  ⟨3693108,3965900⟩,
  ⟨3693062,3965858⟩,
  ⟨3693016,3965816⟩,
  ⟨3692970,3965774⟩,
  ⟨3692924,3965731⟩,
  ⟨3692878,3965689⟩,
  ⟨3692832,3965647⟩,
  ⟨3692786,3965605⟩,
  ⟨3692740,3965563⟩
]

theorem screenB577900Block11296_11328 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11296 screenB577900Boundary11328 screenB577900Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11296 screenB577900Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11328_11360 : List CellEndpoint := [
  ⟨3692694,3965521⟩,
  ⟨3692649,3965479⟩,
  ⟨3692603,3965437⟩,
  ⟨3692557,3965395⟩,
  ⟨3692511,3965352⟩,
  ⟨3692465,3965310⟩,
  ⟨3692419,3965268⟩,
  ⟨3692373,3965226⟩,
  ⟨3692327,3965184⟩,
  ⟨3692282,3965142⟩,
  ⟨3692236,3965100⟩,
  ⟨3692190,3965058⟩,
  ⟨3692144,3965016⟩,
  ⟨3692098,3964974⟩,
  ⟨3692052,3964932⟩,
  ⟨3692006,3964890⟩,
  ⟨3691961,3964848⟩,
  ⟨3691915,3964806⟩,
  ⟨3691869,3964763⟩,
  ⟨3691823,3964721⟩,
  ⟨3691777,3964679⟩,
  ⟨3691732,3964637⟩,
  ⟨3691686,3964595⟩,
  ⟨3691640,3964553⟩,
  ⟨3691594,3964511⟩,
  ⟨3691548,3964469⟩,
  ⟨3691502,3964427⟩,
  ⟨3691457,3964385⟩,
  ⟨3691411,3964343⟩,
  ⟨3691365,3964301⟩,
  ⟨3691319,3964259⟩,
  ⟨3691274,3964217⟩
]

theorem screenB577900Block11328_11360 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11328 screenB577900Boundary11360 screenB577900Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11328 screenB577900Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11360_11392 : List CellEndpoint := [
  ⟨3691228,3964175⟩,
  ⟨3691182,3964133⟩,
  ⟨3691136,3964091⟩,
  ⟨3691090,3964049⟩,
  ⟨3691045,3964007⟩,
  ⟨3690999,3963965⟩,
  ⟨3690953,3963923⟩,
  ⟨3690907,3963881⟩,
  ⟨3690862,3963839⟩,
  ⟨3690816,3963797⟩,
  ⟨3690770,3963755⟩,
  ⟨3690724,3963713⟩,
  ⟨3690679,3963671⟩,
  ⟨3690633,3963629⟩,
  ⟨3690587,3963587⟩,
  ⟨3690541,3963545⟩,
  ⟨3690496,3963503⟩,
  ⟨3690450,3963462⟩,
  ⟨3690404,3963420⟩,
  ⟨3690358,3963378⟩,
  ⟨3690313,3963336⟩,
  ⟨3690267,3963294⟩,
  ⟨3690221,3963252⟩,
  ⟨3690175,3963210⟩,
  ⟨3690130,3963168⟩,
  ⟨3690084,3963126⟩,
  ⟨3690038,3963084⟩,
  ⟨3689993,3963042⟩,
  ⟨3689947,3963000⟩,
  ⟨3689901,3962958⟩,
  ⟨3689856,3962916⟩,
  ⟨3689810,3962875⟩
]

theorem screenB577900Block11360_11392 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11360 screenB577900Boundary11392 screenB577900Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11360 screenB577900Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11392_11424 : List CellEndpoint := [
  ⟨3689764,3962833⟩,
  ⟨3689718,3962791⟩,
  ⟨3689673,3962749⟩,
  ⟨3689627,3962707⟩,
  ⟨3689581,3962665⟩,
  ⟨3689536,3962623⟩,
  ⟨3689490,3962581⟩,
  ⟨3689444,3962539⟩,
  ⟨3689399,3962498⟩,
  ⟨3689353,3962456⟩,
  ⟨3689307,3962414⟩,
  ⟨3689262,3962372⟩,
  ⟨3689216,3962330⟩,
  ⟨3689171,3962288⟩,
  ⟨3689125,3962246⟩,
  ⟨3689079,3962205⟩,
  ⟨3689034,3962163⟩,
  ⟨3688988,3962121⟩,
  ⟨3688942,3962079⟩,
  ⟨3688897,3962037⟩,
  ⟨3688851,3961995⟩,
  ⟨3688806,3961954⟩,
  ⟨3688760,3961912⟩,
  ⟨3688714,3961870⟩,
  ⟨3688669,3961828⟩,
  ⟨3688623,3961786⟩,
  ⟨3688577,3961744⟩,
  ⟨3688532,3961703⟩,
  ⟨3688486,3961661⟩,
  ⟨3688441,3961619⟩,
  ⟨3688395,3961577⟩,
  ⟨3688350,3961535⟩
]

theorem screenB577900Block11392_11424 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11392 screenB577900Boundary11424 screenB577900Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11392 screenB577900Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11424_11456 : List CellEndpoint := [
  ⟨3688304,3961494⟩,
  ⟨3688258,3961452⟩,
  ⟨3688213,3961410⟩,
  ⟨3688167,3961368⟩,
  ⟨3688122,3961326⟩,
  ⟨3688076,3961285⟩,
  ⟨3688031,3961243⟩,
  ⟨3687985,3961201⟩,
  ⟨3687939,3961159⟩,
  ⟨3687894,3961118⟩,
  ⟨3687848,3961076⟩,
  ⟨3687803,3961034⟩,
  ⟨3687757,3960992⟩,
  ⟨3687712,3960951⟩,
  ⟨3687666,3960909⟩,
  ⟨3687621,3960867⟩,
  ⟨3687575,3960825⟩,
  ⟨3687530,3960784⟩,
  ⟨3687484,3960742⟩,
  ⟨3687439,3960700⟩,
  ⟨3687393,3960658⟩,
  ⟨3687348,3960617⟩,
  ⟨3687302,3960575⟩,
  ⟨3687257,3960533⟩,
  ⟨3687211,3960491⟩,
  ⟨3687166,3960450⟩,
  ⟨3687120,3960408⟩,
  ⟨3687075,3960366⟩,
  ⟨3687029,3960325⟩,
  ⟨3686984,3960283⟩,
  ⟨3686938,3960241⟩,
  ⟨3686893,3960200⟩
]

theorem screenB577900Block11424_11456 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11424 screenB577900Boundary11456 screenB577900Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11424 screenB577900Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11456_11488 : List CellEndpoint := [
  ⟨3686847,3960158⟩,
  ⟨3686802,3960116⟩,
  ⟨3686756,3960074⟩,
  ⟨3686711,3960033⟩,
  ⟨3686665,3959991⟩,
  ⟨3686620,3959949⟩,
  ⟨3686574,3959908⟩,
  ⟨3686529,3959866⟩,
  ⟨3686483,3959824⟩,
  ⟨3686438,3959783⟩,
  ⟨3686393,3959741⟩,
  ⟨3686347,3959699⟩,
  ⟨3686302,3959658⟩,
  ⟨3686256,3959616⟩,
  ⟨3686211,3959575⟩,
  ⟨3686165,3959533⟩,
  ⟨3686120,3959491⟩,
  ⟨3686075,3959450⟩,
  ⟨3686029,3959408⟩,
  ⟨3685984,3959366⟩,
  ⟨3685938,3959325⟩,
  ⟨3685893,3959283⟩,
  ⟨3685847,3959241⟩,
  ⟨3685802,3959200⟩,
  ⟨3685757,3959158⟩,
  ⟨3685711,3959117⟩,
  ⟨3685666,3959075⟩,
  ⟨3685620,3959033⟩,
  ⟨3685575,3958992⟩,
  ⟨3685530,3958950⟩,
  ⟨3685484,3958909⟩,
  ⟨3685439,3958867⟩
]

theorem screenB577900Block11456_11488 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11456 screenB577900Boundary11488 screenB577900Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11456 screenB577900Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11488_11520 : List CellEndpoint := [
  ⟨3685394,3958825⟩,
  ⟨3685348,3958784⟩,
  ⟨3685303,3958742⟩,
  ⟨3685257,3958701⟩,
  ⟨3685212,3958659⟩,
  ⟨3685167,3958618⟩,
  ⟨3685121,3958576⟩,
  ⟨3685076,3958534⟩,
  ⟨3685031,3958493⟩,
  ⟨3684985,3958451⟩,
  ⟨3684940,3958410⟩,
  ⟨3684895,3958368⟩,
  ⟨3684849,3958327⟩,
  ⟨3684804,3958285⟩,
  ⟨3684759,3958244⟩,
  ⟨3684713,3958202⟩,
  ⟨3684668,3958160⟩,
  ⟨3684623,3958119⟩,
  ⟨3684577,3958077⟩,
  ⟨3684532,3958036⟩,
  ⟨3684487,3957994⟩,
  ⟨3684441,3957953⟩,
  ⟨3684396,3957911⟩,
  ⟨3684351,3957870⟩,
  ⟨3684305,3957828⟩,
  ⟨3684260,3957787⟩,
  ⟨3684215,3957745⟩,
  ⟨3684170,3957704⟩,
  ⟨3684124,3957662⟩,
  ⟨3684079,3957621⟩,
  ⟨3684034,3957579⟩,
  ⟨3683988,3957538⟩
]

theorem screenB577900Block11488_11520 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11488 screenB577900Boundary11520 screenB577900Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11488 screenB577900Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11520_11552 : List CellEndpoint := [
  ⟨3683943,3957496⟩,
  ⟨3683898,3957455⟩,
  ⟨3683853,3957413⟩,
  ⟨3683807,3957372⟩,
  ⟨3683762,3957330⟩,
  ⟨3683717,3957289⟩,
  ⟨3683672,3957248⟩,
  ⟨3683626,3957206⟩,
  ⟨3683581,3957165⟩,
  ⟨3683536,3957123⟩,
  ⟨3683491,3957082⟩,
  ⟨3683445,3957040⟩,
  ⟨3683400,3956999⟩,
  ⟨3683355,3956957⟩,
  ⟨3683310,3956916⟩,
  ⟨3683264,3956874⟩,
  ⟨3683219,3956833⟩,
  ⟨3683174,3956792⟩,
  ⟨3683129,3956750⟩,
  ⟨3683084,3956709⟩,
  ⟨3683038,3956667⟩,
  ⟨3682993,3956626⟩,
  ⟨3682948,3956584⟩,
  ⟨3682903,3956543⟩,
  ⟨3682858,3956502⟩,
  ⟨3682812,3956460⟩,
  ⟨3682767,3956419⟩,
  ⟨3682722,3956377⟩,
  ⟨3682677,3956336⟩,
  ⟨3682632,3956295⟩,
  ⟨3682586,3956253⟩,
  ⟨3682541,3956212⟩
]

theorem screenB577900Block11520_11552 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11520 screenB577900Boundary11552 screenB577900Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11520 screenB577900Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11552_11584 : List CellEndpoint := [
  ⟨3682496,3956171⟩,
  ⟨3682451,3956129⟩,
  ⟨3682406,3956088⟩,
  ⟨3682361,3956046⟩,
  ⟨3682315,3956005⟩,
  ⟨3682270,3955964⟩,
  ⟨3682225,3955922⟩,
  ⟨3682180,3955881⟩,
  ⟨3682135,3955840⟩,
  ⟨3682090,3955798⟩,
  ⟨3682045,3955757⟩,
  ⟨3681999,3955716⟩,
  ⟨3681954,3955674⟩,
  ⟨3681909,3955633⟩,
  ⟨3681864,3955592⟩,
  ⟨3681819,3955550⟩,
  ⟨3681774,3955509⟩,
  ⟨3681729,3955468⟩,
  ⟨3681683,3955426⟩,
  ⟨3681638,3955385⟩,
  ⟨3681593,3955344⟩,
  ⟨3681548,3955302⟩,
  ⟨3681503,3955261⟩,
  ⟨3681458,3955220⟩,
  ⟨3681413,3955178⟩,
  ⟨3681368,3955137⟩,
  ⟨3681323,3955096⟩,
  ⟨3681278,3955054⟩,
  ⟨3681232,3955013⟩,
  ⟨3681187,3954972⟩,
  ⟨3681142,3954931⟩,
  ⟨3681097,3954889⟩
]

theorem screenB577900Block11552_11584 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11552 screenB577900Boundary11584 screenB577900Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11552 screenB577900Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11584_11616 : List CellEndpoint := [
  ⟨3681052,3954848⟩,
  ⟨3681007,3954807⟩,
  ⟨3680962,3954765⟩,
  ⟨3680917,3954724⟩,
  ⟨3680872,3954683⟩,
  ⟨3680827,3954642⟩,
  ⟨3680782,3954600⟩,
  ⟨3680737,3954559⟩,
  ⟨3680692,3954518⟩,
  ⟨3680647,3954477⟩,
  ⟨3680601,3954435⟩,
  ⟨3680556,3954394⟩,
  ⟨3680511,3954353⟩,
  ⟨3680466,3954312⟩,
  ⟨3680421,3954270⟩,
  ⟨3680376,3954229⟩,
  ⟨3680331,3954188⟩,
  ⟨3680286,3954147⟩,
  ⟨3680241,3954105⟩,
  ⟨3680196,3954064⟩,
  ⟨3680151,3954023⟩,
  ⟨3680106,3953982⟩,
  ⟨3680061,3953941⟩,
  ⟨3680016,3953899⟩,
  ⟨3679971,3953858⟩,
  ⟨3679926,3953817⟩,
  ⟨3679881,3953776⟩,
  ⟨3679836,3953735⟩,
  ⟨3679791,3953693⟩,
  ⟨3679746,3953652⟩,
  ⟨3679701,3953611⟩,
  ⟨3679656,3953570⟩
]

theorem screenB577900Block11584_11616 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11584 screenB577900Boundary11616 screenB577900Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11584 screenB577900Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11616_11648 : List CellEndpoint := [
  ⟨3679611,3953529⟩,
  ⟨3679566,3953487⟩,
  ⟨3679521,3953446⟩,
  ⟨3679476,3953405⟩,
  ⟨3679431,3953364⟩,
  ⟨3679386,3953323⟩,
  ⟨3679341,3953282⟩,
  ⟨3679297,3953241⟩,
  ⟨3679252,3953199⟩,
  ⟨3679207,3953158⟩,
  ⟨3679162,3953117⟩,
  ⟨3679117,3953076⟩,
  ⟨3679072,3953035⟩,
  ⟨3679027,3952994⟩,
  ⟨3678982,3952952⟩,
  ⟨3678937,3952911⟩,
  ⟨3678892,3952870⟩,
  ⟨3678847,3952829⟩,
  ⟨3678802,3952788⟩,
  ⟨3678757,3952747⟩,
  ⟨3678712,3952706⟩,
  ⟨3678668,3952665⟩,
  ⟨3678623,3952624⟩,
  ⟨3678578,3952582⟩,
  ⟨3678533,3952541⟩,
  ⟨3678488,3952500⟩,
  ⟨3678443,3952459⟩,
  ⟨3678398,3952418⟩,
  ⟨3678353,3952377⟩,
  ⟨3678308,3952336⟩,
  ⟨3678263,3952295⟩,
  ⟨3678219,3952254⟩
]

theorem screenB577900Block11616_11648 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11616 screenB577900Boundary11648 screenB577900Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11616 screenB577900Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11648_11680 : List CellEndpoint := [
  ⟨3678174,3952213⟩,
  ⟨3678129,3952172⟩,
  ⟨3678084,3952130⟩,
  ⟨3678039,3952089⟩,
  ⟨3677994,3952048⟩,
  ⟨3677949,3952007⟩,
  ⟨3677905,3951966⟩,
  ⟨3677860,3951925⟩,
  ⟨3677815,3951884⟩,
  ⟨3677770,3951843⟩,
  ⟨3677725,3951802⟩,
  ⟨3677680,3951761⟩,
  ⟨3677635,3951720⟩,
  ⟨3677591,3951679⟩,
  ⟨3677546,3951638⟩,
  ⟨3677501,3951597⟩,
  ⟨3677456,3951556⟩,
  ⟨3677411,3951515⟩,
  ⟨3677366,3951474⟩,
  ⟨3677322,3951433⟩,
  ⟨3677277,3951392⟩,
  ⟨3677232,3951351⟩,
  ⟨3677187,3951310⟩,
  ⟨3677142,3951269⟩,
  ⟨3677098,3951228⟩,
  ⟨3677053,3951187⟩,
  ⟨3677008,3951146⟩,
  ⟨3676963,3951105⟩,
  ⟨3676918,3951064⟩,
  ⟨3676874,3951023⟩,
  ⟨3676829,3950982⟩,
  ⟨3676784,3950941⟩
]

theorem screenB577900Block11648_11680 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11648 screenB577900Boundary11680 screenB577900Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11648 screenB577900Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11680_11712 : List CellEndpoint := [
  ⟨3676739,3950900⟩,
  ⟨3676695,3950859⟩,
  ⟨3676650,3950818⟩,
  ⟨3676605,3950777⟩,
  ⟨3676560,3950736⟩,
  ⟨3676516,3950695⟩,
  ⟨3676471,3950654⟩,
  ⟨3676426,3950613⟩,
  ⟨3676381,3950572⟩,
  ⟨3676337,3950531⟩,
  ⟨3676292,3950490⟩,
  ⟨3676247,3950449⟩,
  ⟨3676202,3950408⟩,
  ⟨3676158,3950367⟩,
  ⟨3676113,3950326⟩,
  ⟨3676068,3950285⟩,
  ⟨3676023,3950245⟩,
  ⟨3675979,3950204⟩,
  ⟨3675934,3950163⟩,
  ⟨3675889,3950122⟩,
  ⟨3675844,3950081⟩,
  ⟨3675800,3950040⟩,
  ⟨3675755,3949999⟩,
  ⟨3675710,3949958⟩,
  ⟨3675666,3949917⟩,
  ⟨3675621,3949876⟩,
  ⟨3675576,3949835⟩,
  ⟨3675532,3949795⟩,
  ⟨3675487,3949754⟩,
  ⟨3675442,3949713⟩,
  ⟨3675397,3949672⟩,
  ⟨3675353,3949631⟩
]

theorem screenB577900Block11680_11712 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11680 screenB577900Boundary11712 screenB577900Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11680 screenB577900Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11712_11744 : List CellEndpoint := [
  ⟨3675308,3949590⟩,
  ⟨3675263,3949549⟩,
  ⟨3675219,3949508⟩,
  ⟨3675174,3949467⟩,
  ⟨3675129,3949427⟩,
  ⟨3675085,3949386⟩,
  ⟨3675040,3949345⟩,
  ⟨3674995,3949304⟩,
  ⟨3674951,3949263⟩,
  ⟨3674906,3949222⟩,
  ⟨3674861,3949182⟩,
  ⟨3674817,3949141⟩,
  ⟨3674772,3949100⟩,
  ⟨3674727,3949059⟩,
  ⟨3674683,3949018⟩,
  ⟨3674638,3948977⟩,
  ⟨3674594,3948936⟩,
  ⟨3674549,3948896⟩,
  ⟨3674504,3948855⟩,
  ⟨3674460,3948814⟩,
  ⟨3674415,3948773⟩,
  ⟨3674370,3948732⟩,
  ⟨3674326,3948692⟩,
  ⟨3674281,3948651⟩,
  ⟨3674237,3948610⟩,
  ⟨3674192,3948569⟩,
  ⟨3674147,3948528⟩,
  ⟨3674103,3948488⟩,
  ⟨3674058,3948447⟩,
  ⟨3674014,3948406⟩,
  ⟨3673969,3948365⟩,
  ⟨3673924,3948324⟩
]

theorem screenB577900Block11712_11744 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11712 screenB577900Boundary11744 screenB577900Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11712 screenB577900Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11744_11776 : List CellEndpoint := [
  ⟨3673880,3948284⟩,
  ⟨3673835,3948243⟩,
  ⟨3673791,3948202⟩,
  ⟨3673746,3948161⟩,
  ⟨3673701,3948121⟩,
  ⟨3673657,3948080⟩,
  ⟨3673612,3948039⟩,
  ⟨3673568,3947998⟩,
  ⟨3673523,3947958⟩,
  ⟨3673479,3947917⟩,
  ⟨3673434,3947876⟩,
  ⟨3673390,3947835⟩,
  ⟨3673345,3947795⟩,
  ⟨3673300,3947754⟩,
  ⟨3673256,3947713⟩,
  ⟨3673211,3947672⟩,
  ⟨3673167,3947632⟩,
  ⟨3673122,3947591⟩,
  ⟨3673078,3947550⟩,
  ⟨3673033,3947509⟩,
  ⟨3672989,3947469⟩,
  ⟨3672944,3947428⟩,
  ⟨3672900,3947387⟩,
  ⟨3672855,3947347⟩,
  ⟨3672811,3947306⟩,
  ⟨3672766,3947265⟩,
  ⟨3672722,3947224⟩,
  ⟨3672677,3947184⟩,
  ⟨3672633,3947143⟩,
  ⟨3672588,3947102⟩,
  ⟨3672544,3947062⟩,
  ⟨3672499,3947021⟩
]

theorem screenB577900Block11744_11776 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11744 screenB577900Boundary11776 screenB577900Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11744 screenB577900Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11776_11808 : List CellEndpoint := [
  ⟨3672455,3946980⟩,
  ⟨3672410,3946940⟩,
  ⟨3672366,3946899⟩,
  ⟨3672321,3946858⟩,
  ⟨3672277,3946818⟩,
  ⟨3672232,3946777⟩,
  ⟨3672188,3946736⟩,
  ⟨3672144,3946696⟩,
  ⟨3672099,3946655⟩,
  ⟨3672055,3946614⟩,
  ⟨3672010,3946574⟩,
  ⟨3671966,3946533⟩,
  ⟨3671921,3946492⟩,
  ⟨3671877,3946452⟩,
  ⟨3671832,3946411⟩,
  ⟨3671788,3946371⟩,
  ⟨3671743,3946330⟩,
  ⟨3671699,3946289⟩,
  ⟨3671655,3946249⟩,
  ⟨3671610,3946208⟩,
  ⟨3671566,3946167⟩,
  ⟨3671521,3946127⟩,
  ⟨3671477,3946086⟩,
  ⟨3671432,3946046⟩,
  ⟨3671388,3946005⟩,
  ⟨3671344,3945964⟩,
  ⟨3671299,3945924⟩,
  ⟨3671255,3945883⟩,
  ⟨3671210,3945843⟩,
  ⟨3671166,3945802⟩,
  ⟨3671122,3945761⟩,
  ⟨3671077,3945721⟩
]

theorem screenB577900Block11776_11808 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11776 screenB577900Boundary11808 screenB577900Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11776 screenB577900Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11808_11840 : List CellEndpoint := [
  ⟨3671033,3945680⟩,
  ⟨3670988,3945640⟩,
  ⟨3670944,3945599⟩,
  ⟨3670900,3945558⟩,
  ⟨3670855,3945518⟩,
  ⟨3670811,3945477⟩,
  ⟨3670767,3945437⟩,
  ⟨3670722,3945396⟩,
  ⟨3670678,3945356⟩,
  ⟨3670633,3945315⟩,
  ⟨3670589,3945275⟩,
  ⟨3670545,3945234⟩,
  ⟨3670500,3945193⟩,
  ⟨3670456,3945153⟩,
  ⟨3670412,3945112⟩,
  ⟨3670367,3945072⟩,
  ⟨3670323,3945031⟩,
  ⟨3670279,3944991⟩,
  ⟨3670234,3944950⟩,
  ⟨3670190,3944910⟩,
  ⟨3670146,3944869⟩,
  ⟨3670101,3944829⟩,
  ⟨3670057,3944788⟩,
  ⟨3670013,3944748⟩,
  ⟨3669968,3944707⟩,
  ⟨3669924,3944667⟩,
  ⟨3669880,3944626⟩,
  ⟨3669835,3944586⟩,
  ⟨3669791,3944545⟩,
  ⟨3669747,3944505⟩,
  ⟨3669702,3944464⟩,
  ⟨3669658,3944424⟩
]

theorem screenB577900Block11808_11840 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11808 screenB577900Boundary11840 screenB577900Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11808 screenB577900Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11840_11872 : List CellEndpoint := [
  ⟨3669614,3944383⟩,
  ⟨3669570,3944343⟩,
  ⟨3669525,3944302⟩,
  ⟨3669481,3944262⟩,
  ⟨3669437,3944221⟩,
  ⟨3669392,3944181⟩,
  ⟨3669348,3944140⟩,
  ⟨3669304,3944100⟩,
  ⟨3669260,3944059⟩,
  ⟨3669215,3944019⟩,
  ⟨3669171,3943979⟩,
  ⟨3669127,3943938⟩,
  ⟨3669083,3943898⟩,
  ⟨3669038,3943857⟩,
  ⟨3668994,3943817⟩,
  ⟨3668950,3943776⟩,
  ⟨3668906,3943736⟩,
  ⟨3668861,3943695⟩,
  ⟨3668817,3943655⟩,
  ⟨3668773,3943615⟩,
  ⟨3668729,3943574⟩,
  ⟨3668684,3943534⟩,
  ⟨3668640,3943493⟩,
  ⟨3668596,3943453⟩,
  ⟨3668552,3943412⟩,
  ⟨3668507,3943372⟩,
  ⟨3668463,3943332⟩,
  ⟨3668419,3943291⟩,
  ⟨3668375,3943251⟩,
  ⟨3668331,3943210⟩,
  ⟨3668286,3943170⟩,
  ⟨3668242,3943130⟩
]

theorem screenB577900Block11840_11872 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11840 screenB577900Boundary11872 screenB577900Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11840 screenB577900Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11872_11904 : List CellEndpoint := [
  ⟨3668198,3943089⟩,
  ⟨3668154,3943049⟩,
  ⟨3668110,3943009⟩,
  ⟨3668065,3942968⟩,
  ⟨3668021,3942928⟩,
  ⟨3667977,3942887⟩,
  ⟨3667933,3942847⟩,
  ⟨3667889,3942807⟩,
  ⟨3667845,3942766⟩,
  ⟨3667800,3942726⟩,
  ⟨3667756,3942686⟩,
  ⟨3667712,3942645⟩,
  ⟨3667668,3942605⟩,
  ⟨3667624,3942565⟩,
  ⟨3667580,3942524⟩,
  ⟨3667535,3942484⟩,
  ⟨3667491,3942444⟩,
  ⟨3667447,3942403⟩,
  ⟨3667403,3942363⟩,
  ⟨3667359,3942323⟩,
  ⟨3667315,3942282⟩,
  ⟨3667271,3942242⟩,
  ⟨3667226,3942202⟩,
  ⟨3667182,3942161⟩,
  ⟨3667138,3942121⟩,
  ⟨3667094,3942081⟩,
  ⟨3667050,3942040⟩,
  ⟨3667006,3942000⟩,
  ⟨3666962,3941960⟩,
  ⟨3666918,3941919⟩,
  ⟨3666873,3941879⟩,
  ⟨3666829,3941839⟩
]

theorem screenB577900Block11872_11904 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11872 screenB577900Boundary11904 screenB577900Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11872 screenB577900Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11904_11936 : List CellEndpoint := [
  ⟨3666785,3941799⟩,
  ⟨3666741,3941758⟩,
  ⟨3666697,3941718⟩,
  ⟨3666653,3941678⟩,
  ⟨3666609,3941637⟩,
  ⟨3666565,3941597⟩,
  ⟨3666521,3941557⟩,
  ⟨3666477,3941517⟩,
  ⟨3666433,3941476⟩,
  ⟨3666389,3941436⟩,
  ⟨3666344,3941396⟩,
  ⟨3666300,3941356⟩,
  ⟨3666256,3941315⟩,
  ⟨3666212,3941275⟩,
  ⟨3666168,3941235⟩,
  ⟨3666124,3941195⟩,
  ⟨3666080,3941154⟩,
  ⟨3666036,3941114⟩,
  ⟨3665992,3941074⟩,
  ⟨3665948,3941034⟩,
  ⟨3665904,3940993⟩,
  ⟨3665860,3940953⟩,
  ⟨3665816,3940913⟩,
  ⟨3665772,3940873⟩,
  ⟨3665728,3940832⟩,
  ⟨3665684,3940792⟩,
  ⟨3665640,3940752⟩,
  ⟨3665596,3940712⟩,
  ⟨3665552,3940672⟩,
  ⟨3665508,3940631⟩,
  ⟨3665464,3940591⟩,
  ⟨3665420,3940551⟩
]

theorem screenB577900Block11904_11936 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11904 screenB577900Boundary11936 screenB577900Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11904 screenB577900Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11936_11968 : List CellEndpoint := [
  ⟨3665376,3940511⟩,
  ⟨3665332,3940471⟩,
  ⟨3665288,3940430⟩,
  ⟨3665244,3940390⟩,
  ⟨3665200,3940350⟩,
  ⟨3665156,3940310⟩,
  ⟨3665112,3940270⟩,
  ⟨3665068,3940230⟩,
  ⟨3665024,3940189⟩,
  ⟨3664980,3940149⟩,
  ⟨3664936,3940109⟩,
  ⟨3664892,3940069⟩,
  ⟨3664848,3940029⟩,
  ⟨3664804,3939989⟩,
  ⟨3664760,3939948⟩,
  ⟨3664716,3939908⟩,
  ⟨3664672,3939868⟩,
  ⟨3664628,3939828⟩,
  ⟨3664584,3939788⟩,
  ⟨3664540,3939748⟩,
  ⟨3664496,3939708⟩,
  ⟨3664452,3939667⟩,
  ⟨3664408,3939627⟩,
  ⟨3664364,3939587⟩,
  ⟨3664320,3939547⟩,
  ⟨3664276,3939507⟩,
  ⟨3664232,3939467⟩,
  ⟨3664188,3939427⟩,
  ⟨3664144,3939387⟩,
  ⟨3664100,3939346⟩,
  ⟨3664056,3939306⟩,
  ⟨3664013,3939266⟩
]

theorem screenB577900Block11936_11968 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11936 screenB577900Boundary11968 screenB577900Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11936 screenB577900Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11968_12000 : List CellEndpoint := [
  ⟨3663969,3939226⟩,
  ⟨3663925,3939186⟩,
  ⟨3663881,3939146⟩,
  ⟨3663837,3939106⟩,
  ⟨3663793,3939066⟩,
  ⟨3663749,3939026⟩,
  ⟨3663705,3938986⟩,
  ⟨3663661,3938946⟩,
  ⟨3663617,3938906⟩,
  ⟨3663573,3938865⟩,
  ⟨3663530,3938825⟩,
  ⟨3663486,3938785⟩,
  ⟨3663442,3938745⟩,
  ⟨3663398,3938705⟩,
  ⟨3663354,3938665⟩,
  ⟨3663310,3938625⟩,
  ⟨3663266,3938585⟩,
  ⟨3663222,3938545⟩,
  ⟨3663179,3938505⟩,
  ⟨3663135,3938465⟩,
  ⟨3663091,3938425⟩,
  ⟨3663047,3938385⟩,
  ⟨3663003,3938345⟩,
  ⟨3662959,3938305⟩,
  ⟨3662915,3938265⟩,
  ⟨3662872,3938225⟩,
  ⟨3662828,3938185⟩,
  ⟨3662784,3938145⟩,
  ⟨3662740,3938105⟩,
  ⟨3662696,3938065⟩,
  ⟨3662652,3938025⟩,
  ⟨3662609,3937985⟩
]

theorem screenB577900Block11968_12000 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11968 screenB577900Boundary12000 screenB577900Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 11968 screenB577900Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12000_12032 : List CellEndpoint := [
  ⟨3662565,3937945⟩,
  ⟨3662521,3937905⟩,
  ⟨3662477,3937865⟩,
  ⟨3662433,3937825⟩,
  ⟨3662390,3937785⟩,
  ⟨3662346,3937745⟩,
  ⟨3662302,3937705⟩,
  ⟨3662258,3937665⟩,
  ⟨3662214,3937625⟩,
  ⟨3662171,3937585⟩,
  ⟨3662127,3937545⟩,
  ⟨3662083,3937505⟩,
  ⟨3662039,3937465⟩,
  ⟨3661995,3937425⟩,
  ⟨3661952,3937385⟩,
  ⟨3661908,3937345⟩,
  ⟨3661864,3937305⟩,
  ⟨3661820,3937265⟩,
  ⟨3661777,3937225⟩,
  ⟨3661733,3937185⟩,
  ⟨3661689,3937145⟩,
  ⟨3661645,3937105⟩,
  ⟨3661602,3937065⟩,
  ⟨3661558,3937025⟩,
  ⟨3661514,3936985⟩,
  ⟨3661470,3936945⟩,
  ⟨3661427,3936906⟩,
  ⟨3661383,3936866⟩,
  ⟨3661339,3936826⟩,
  ⟨3661295,3936786⟩,
  ⟨3661252,3936746⟩,
  ⟨3661208,3936706⟩
]

theorem screenB577900Block12000_12032 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12000 screenB577900Boundary12032 screenB577900Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12000 screenB577900Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12032_12064 : List CellEndpoint := [
  ⟨3661164,3936666⟩,
  ⟨3661120,3936626⟩,
  ⟨3661077,3936586⟩,
  ⟨3661033,3936546⟩,
  ⟨3660989,3936506⟩,
  ⟨3660946,3936467⟩,
  ⟨3660902,3936427⟩,
  ⟨3660858,3936387⟩,
  ⟨3660814,3936347⟩,
  ⟨3660771,3936307⟩,
  ⟨3660727,3936267⟩,
  ⟨3660683,3936227⟩,
  ⟨3660640,3936187⟩,
  ⟨3660596,3936148⟩,
  ⟨3660552,3936108⟩,
  ⟨3660509,3936068⟩,
  ⟨3660465,3936028⟩,
  ⟨3660421,3935988⟩,
  ⟨3660378,3935948⟩,
  ⟨3660334,3935908⟩,
  ⟨3660290,3935869⟩,
  ⟨3660247,3935829⟩,
  ⟨3660203,3935789⟩,
  ⟨3660159,3935749⟩,
  ⟨3660116,3935709⟩,
  ⟨3660072,3935669⟩,
  ⟨3660028,3935629⟩,
  ⟨3659985,3935590⟩,
  ⟨3659941,3935550⟩,
  ⟨3659897,3935510⟩,
  ⟨3659854,3935470⟩,
  ⟨3659810,3935430⟩
]

theorem screenB577900Block12032_12064 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12032 screenB577900Boundary12064 screenB577900Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12032 screenB577900Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12064_12096 : List CellEndpoint := [
  ⟨3659766,3935391⟩,
  ⟨3659723,3935351⟩,
  ⟨3659679,3935311⟩,
  ⟨3659635,3935271⟩,
  ⟨3659592,3935231⟩,
  ⟨3659548,3935192⟩,
  ⟨3659505,3935152⟩,
  ⟨3659461,3935112⟩,
  ⟨3659417,3935072⟩,
  ⟨3659374,3935032⟩,
  ⟨3659330,3934993⟩,
  ⟨3659287,3934953⟩,
  ⟨3659243,3934913⟩,
  ⟨3659199,3934873⟩,
  ⟨3659156,3934833⟩,
  ⟨3659112,3934794⟩,
  ⟨3659069,3934754⟩,
  ⟨3659025,3934714⟩,
  ⟨3658981,3934674⟩,
  ⟨3658938,3934635⟩,
  ⟨3658894,3934595⟩,
  ⟨3658851,3934555⟩,
  ⟨3658807,3934515⟩,
  ⟨3658763,3934476⟩,
  ⟨3658720,3934436⟩,
  ⟨3658676,3934396⟩,
  ⟨3658633,3934356⟩,
  ⟨3658589,3934317⟩,
  ⟨3658546,3934277⟩,
  ⟨3658502,3934237⟩,
  ⟨3658458,3934197⟩,
  ⟨3658415,3934158⟩
]

theorem screenB577900Block12064_12096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12064 screenB577900Boundary12096 screenB577900Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12064 screenB577900Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12096_12128 : List CellEndpoint := [
  ⟨3658371,3934118⟩,
  ⟨3658328,3934078⟩,
  ⟨3658284,3934039⟩,
  ⟨3658241,3933999⟩,
  ⟨3658197,3933959⟩,
  ⟨3658154,3933919⟩,
  ⟨3658110,3933880⟩,
  ⟨3658067,3933840⟩,
  ⟨3658023,3933800⟩,
  ⟨3657979,3933761⟩,
  ⟨3657936,3933721⟩,
  ⟨3657892,3933681⟩,
  ⟨3657849,3933642⟩,
  ⟨3657805,3933602⟩,
  ⟨3657762,3933562⟩,
  ⟨3657718,3933523⟩,
  ⟨3657675,3933483⟩,
  ⟨3657631,3933443⟩,
  ⟨3657588,3933404⟩,
  ⟨3657544,3933364⟩,
  ⟨3657501,3933324⟩,
  ⟨3657457,3933285⟩,
  ⟨3657414,3933245⟩,
  ⟨3657370,3933205⟩,
  ⟨3657327,3933166⟩,
  ⟨3657284,3933126⟩,
  ⟨3657240,3933086⟩,
  ⟨3657197,3933047⟩,
  ⟨3657153,3933007⟩,
  ⟨3657110,3932967⟩,
  ⟨3657066,3932928⟩,
  ⟨3657023,3932888⟩
]

theorem screenB577900Block12096_12128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12096 screenB577900Boundary12128 screenB577900Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12096 screenB577900Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12128_12160 : List CellEndpoint := [
  ⟨3656979,3932849⟩,
  ⟨3656936,3932809⟩,
  ⟨3656892,3932769⟩,
  ⟨3656849,3932730⟩,
  ⟨3656805,3932690⟩,
  ⟨3656762,3932650⟩,
  ⟨3656719,3932611⟩,
  ⟨3656675,3932571⟩,
  ⟨3656632,3932532⟩,
  ⟨3656588,3932492⟩,
  ⟨3656545,3932452⟩,
  ⟨3656501,3932413⟩,
  ⟨3656458,3932373⟩,
  ⟨3656415,3932334⟩,
  ⟨3656371,3932294⟩,
  ⟨3656328,3932254⟩,
  ⟨3656284,3932215⟩,
  ⟨3656241,3932175⟩,
  ⟨3656198,3932136⟩,
  ⟨3656154,3932096⟩,
  ⟨3656111,3932057⟩,
  ⟨3656067,3932017⟩,
  ⟨3656024,3931977⟩,
  ⟨3655981,3931938⟩,
  ⟨3655937,3931898⟩,
  ⟨3655894,3931859⟩,
  ⟨3655851,3931819⟩,
  ⟨3655807,3931780⟩,
  ⟨3655764,3931740⟩,
  ⟨3655720,3931701⟩,
  ⟨3655677,3931661⟩,
  ⟨3655634,3931622⟩
]

theorem screenB577900Block12128_12160 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12128 screenB577900Boundary12160 screenB577900Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12128 screenB577900Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12160_12192 : List CellEndpoint := [
  ⟨3655590,3931582⟩,
  ⟨3655547,3931542⟩,
  ⟨3655504,3931503⟩,
  ⟨3655460,3931463⟩,
  ⟨3655417,3931424⟩,
  ⟨3655374,3931384⟩,
  ⟨3655330,3931345⟩,
  ⟨3655287,3931305⟩,
  ⟨3655243,3931266⟩,
  ⟨3655200,3931226⟩,
  ⟨3655157,3931187⟩,
  ⟨3655113,3931147⟩,
  ⟨3655070,3931108⟩,
  ⟨3655027,3931068⟩,
  ⟨3654984,3931029⟩,
  ⟨3654940,3930989⟩,
  ⟨3654897,3930950⟩,
  ⟨3654854,3930910⟩,
  ⟨3654810,3930871⟩,
  ⟨3654767,3930831⟩,
  ⟨3654724,3930792⟩,
  ⟨3654680,3930752⟩,
  ⟨3654637,3930713⟩,
  ⟨3654594,3930673⟩,
  ⟨3654550,3930634⟩,
  ⟨3654507,3930595⟩,
  ⟨3654464,3930555⟩,
  ⟨3654421,3930516⟩,
  ⟨3654377,3930476⟩,
  ⟨3654334,3930437⟩,
  ⟨3654291,3930397⟩,
  ⟨3654248,3930358⟩
]

theorem screenB577900Block12160_12192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12160 screenB577900Boundary12192 screenB577900Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12160 screenB577900Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12192_12224 : List CellEndpoint := [
  ⟨3654204,3930318⟩,
  ⟨3654161,3930279⟩,
  ⟨3654118,3930240⟩,
  ⟨3654074,3930200⟩,
  ⟨3654031,3930161⟩,
  ⟨3653988,3930121⟩,
  ⟨3653945,3930082⟩,
  ⟨3653901,3930042⟩,
  ⟨3653858,3930003⟩,
  ⟨3653815,3929964⟩,
  ⟨3653772,3929924⟩,
  ⟨3653729,3929885⟩,
  ⟨3653685,3929845⟩,
  ⟨3653642,3929806⟩,
  ⟨3653599,3929767⟩,
  ⟨3653556,3929727⟩,
  ⟨3653512,3929688⟩,
  ⟨3653469,3929648⟩,
  ⟨3653426,3929609⟩,
  ⟨3653383,3929570⟩,
  ⟨3653339,3929530⟩,
  ⟨3653296,3929491⟩,
  ⟨3653253,3929451⟩,
  ⟨3653210,3929412⟩,
  ⟨3653167,3929373⟩,
  ⟨3653123,3929333⟩,
  ⟨3653080,3929294⟩,
  ⟨3653037,3929255⟩,
  ⟨3652994,3929215⟩,
  ⟨3652951,3929176⟩,
  ⟨3652907,3929136⟩,
  ⟨3652864,3929097⟩
]

theorem screenB577900Block12192_12224 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12192 screenB577900Boundary12224 screenB577900Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12192 screenB577900Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12224_12256 : List CellEndpoint := [
  ⟨3652821,3929058⟩,
  ⟨3652778,3929018⟩,
  ⟨3652735,3928979⟩,
  ⟨3652691,3928940⟩,
  ⟨3652648,3928900⟩,
  ⟨3652605,3928861⟩,
  ⟨3652562,3928822⟩,
  ⟨3652519,3928782⟩,
  ⟨3652476,3928743⟩,
  ⟨3652432,3928704⟩,
  ⟨3652389,3928664⟩,
  ⟨3652346,3928625⟩,
  ⟨3652303,3928586⟩,
  ⟨3652260,3928546⟩,
  ⟨3652217,3928507⟩,
  ⟨3652174,3928468⟩,
  ⟨3652130,3928429⟩,
  ⟨3652087,3928389⟩,
  ⟨3652044,3928350⟩,
  ⟨3652001,3928311⟩,
  ⟨3651958,3928271⟩,
  ⟨3651915,3928232⟩,
  ⟨3651872,3928193⟩,
  ⟨3651828,3928154⟩,
  ⟨3651785,3928114⟩,
  ⟨3651742,3928075⟩,
  ⟨3651699,3928036⟩,
  ⟨3651656,3927996⟩,
  ⟨3651613,3927957⟩,
  ⟨3651570,3927918⟩,
  ⟨3651527,3927879⟩,
  ⟨3651484,3927839⟩
]

theorem screenB577900Block12224_12256 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12224 screenB577900Boundary12256 screenB577900Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12224 screenB577900Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows12256_12288 : List CellEndpoint := [
  ⟨3651441,3927800⟩,
  ⟨3651397,3927761⟩,
  ⟨3651354,3927722⟩,
  ⟨3651311,3927682⟩,
  ⟨3651268,3927643⟩,
  ⟨3651225,3927604⟩,
  ⟨3651182,3927565⟩,
  ⟨3651139,3927525⟩,
  ⟨3651096,3927486⟩,
  ⟨3651053,3927447⟩,
  ⟨3651010,3927408⟩,
  ⟨3650967,3927368⟩,
  ⟨3650924,3927329⟩,
  ⟨3650881,3927290⟩,
  ⟨3650837,3927251⟩,
  ⟨3650794,3927212⟩,
  ⟨3650751,3927172⟩,
  ⟨3650708,3927133⟩,
  ⟨3650665,3927094⟩,
  ⟨3650622,3927055⟩,
  ⟨3650579,3927016⟩,
  ⟨3650536,3926976⟩,
  ⟨3650493,3926937⟩,
  ⟨3650450,3926898⟩,
  ⟨3650407,3926859⟩,
  ⟨3650364,3926820⟩,
  ⟨3650321,3926780⟩,
  ⟨3650278,3926741⟩,
  ⟨3650235,3926702⟩,
  ⟨3650192,3926663⟩,
  ⟨3650149,3926624⟩,
  ⟨3650106,3926584⟩
]

theorem screenB577900Block12256_12288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12256 screenB577900Boundary12288 screenB577900Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 12256 screenB577900Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows11264_11328 : List CellEndpoint := screenB577900Rows11264_11296++screenB577900Rows11296_11328
theorem screenB577900Block11264_11328 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11264 screenB577900Boundary11328 screenB577900Rows11264_11328 :=
  screenB577900Block11264_11296.append screenB577900Block11296_11328

def screenB577900Rows11328_11392 : List CellEndpoint := screenB577900Rows11328_11360++screenB577900Rows11360_11392
theorem screenB577900Block11328_11392 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11328 screenB577900Boundary11392 screenB577900Rows11328_11392 :=
  screenB577900Block11328_11360.append screenB577900Block11360_11392

def screenB577900Rows11264_11392 : List CellEndpoint := screenB577900Rows11264_11328++screenB577900Rows11328_11392
theorem screenB577900Block11264_11392 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11264 screenB577900Boundary11392 screenB577900Rows11264_11392 :=
  screenB577900Block11264_11328.append screenB577900Block11328_11392

def screenB577900Rows11392_11456 : List CellEndpoint := screenB577900Rows11392_11424++screenB577900Rows11424_11456
theorem screenB577900Block11392_11456 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11392 screenB577900Boundary11456 screenB577900Rows11392_11456 :=
  screenB577900Block11392_11424.append screenB577900Block11424_11456

def screenB577900Rows11456_11520 : List CellEndpoint := screenB577900Rows11456_11488++screenB577900Rows11488_11520
theorem screenB577900Block11456_11520 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11456 screenB577900Boundary11520 screenB577900Rows11456_11520 :=
  screenB577900Block11456_11488.append screenB577900Block11488_11520

def screenB577900Rows11392_11520 : List CellEndpoint := screenB577900Rows11392_11456++screenB577900Rows11456_11520
theorem screenB577900Block11392_11520 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11392 screenB577900Boundary11520 screenB577900Rows11392_11520 :=
  screenB577900Block11392_11456.append screenB577900Block11456_11520

def screenB577900Rows11264_11520 : List CellEndpoint := screenB577900Rows11264_11392++screenB577900Rows11392_11520
theorem screenB577900Block11264_11520 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11264 screenB577900Boundary11520 screenB577900Rows11264_11520 :=
  screenB577900Block11264_11392.append screenB577900Block11392_11520

def screenB577900Rows11520_11584 : List CellEndpoint := screenB577900Rows11520_11552++screenB577900Rows11552_11584
theorem screenB577900Block11520_11584 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11520 screenB577900Boundary11584 screenB577900Rows11520_11584 :=
  screenB577900Block11520_11552.append screenB577900Block11552_11584

def screenB577900Rows11584_11648 : List CellEndpoint := screenB577900Rows11584_11616++screenB577900Rows11616_11648
theorem screenB577900Block11584_11648 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11584 screenB577900Boundary11648 screenB577900Rows11584_11648 :=
  screenB577900Block11584_11616.append screenB577900Block11616_11648

def screenB577900Rows11520_11648 : List CellEndpoint := screenB577900Rows11520_11584++screenB577900Rows11584_11648
theorem screenB577900Block11520_11648 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11520 screenB577900Boundary11648 screenB577900Rows11520_11648 :=
  screenB577900Block11520_11584.append screenB577900Block11584_11648

def screenB577900Rows11648_11712 : List CellEndpoint := screenB577900Rows11648_11680++screenB577900Rows11680_11712
theorem screenB577900Block11648_11712 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11648 screenB577900Boundary11712 screenB577900Rows11648_11712 :=
  screenB577900Block11648_11680.append screenB577900Block11680_11712

def screenB577900Rows11712_11776 : List CellEndpoint := screenB577900Rows11712_11744++screenB577900Rows11744_11776
theorem screenB577900Block11712_11776 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11712 screenB577900Boundary11776 screenB577900Rows11712_11776 :=
  screenB577900Block11712_11744.append screenB577900Block11744_11776

def screenB577900Rows11648_11776 : List CellEndpoint := screenB577900Rows11648_11712++screenB577900Rows11712_11776
theorem screenB577900Block11648_11776 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11648 screenB577900Boundary11776 screenB577900Rows11648_11776 :=
  screenB577900Block11648_11712.append screenB577900Block11712_11776

def screenB577900Rows11520_11776 : List CellEndpoint := screenB577900Rows11520_11648++screenB577900Rows11648_11776
theorem screenB577900Block11520_11776 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11520 screenB577900Boundary11776 screenB577900Rows11520_11776 :=
  screenB577900Block11520_11648.append screenB577900Block11648_11776

def screenB577900Rows11264_11776 : List CellEndpoint := screenB577900Rows11264_11520++screenB577900Rows11520_11776
theorem screenB577900Block11264_11776 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11264 screenB577900Boundary11776 screenB577900Rows11264_11776 :=
  screenB577900Block11264_11520.append screenB577900Block11520_11776

def screenB577900Rows11776_11840 : List CellEndpoint := screenB577900Rows11776_11808++screenB577900Rows11808_11840
theorem screenB577900Block11776_11840 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11776 screenB577900Boundary11840 screenB577900Rows11776_11840 :=
  screenB577900Block11776_11808.append screenB577900Block11808_11840

def screenB577900Rows11840_11904 : List CellEndpoint := screenB577900Rows11840_11872++screenB577900Rows11872_11904
theorem screenB577900Block11840_11904 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11840 screenB577900Boundary11904 screenB577900Rows11840_11904 :=
  screenB577900Block11840_11872.append screenB577900Block11872_11904

def screenB577900Rows11776_11904 : List CellEndpoint := screenB577900Rows11776_11840++screenB577900Rows11840_11904
theorem screenB577900Block11776_11904 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11776 screenB577900Boundary11904 screenB577900Rows11776_11904 :=
  screenB577900Block11776_11840.append screenB577900Block11840_11904

def screenB577900Rows11904_11968 : List CellEndpoint := screenB577900Rows11904_11936++screenB577900Rows11936_11968
theorem screenB577900Block11904_11968 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11904 screenB577900Boundary11968 screenB577900Rows11904_11968 :=
  screenB577900Block11904_11936.append screenB577900Block11936_11968

def screenB577900Rows11968_12032 : List CellEndpoint := screenB577900Rows11968_12000++screenB577900Rows12000_12032
theorem screenB577900Block11968_12032 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11968 screenB577900Boundary12032 screenB577900Rows11968_12032 :=
  screenB577900Block11968_12000.append screenB577900Block12000_12032

def screenB577900Rows11904_12032 : List CellEndpoint := screenB577900Rows11904_11968++screenB577900Rows11968_12032
theorem screenB577900Block11904_12032 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11904 screenB577900Boundary12032 screenB577900Rows11904_12032 :=
  screenB577900Block11904_11968.append screenB577900Block11968_12032

def screenB577900Rows11776_12032 : List CellEndpoint := screenB577900Rows11776_11904++screenB577900Rows11904_12032
theorem screenB577900Block11776_12032 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11776 screenB577900Boundary12032 screenB577900Rows11776_12032 :=
  screenB577900Block11776_11904.append screenB577900Block11904_12032

def screenB577900Rows12032_12096 : List CellEndpoint := screenB577900Rows12032_12064++screenB577900Rows12064_12096
theorem screenB577900Block12032_12096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12032 screenB577900Boundary12096 screenB577900Rows12032_12096 :=
  screenB577900Block12032_12064.append screenB577900Block12064_12096

def screenB577900Rows12096_12160 : List CellEndpoint := screenB577900Rows12096_12128++screenB577900Rows12128_12160
theorem screenB577900Block12096_12160 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12096 screenB577900Boundary12160 screenB577900Rows12096_12160 :=
  screenB577900Block12096_12128.append screenB577900Block12128_12160

def screenB577900Rows12032_12160 : List CellEndpoint := screenB577900Rows12032_12096++screenB577900Rows12096_12160
theorem screenB577900Block12032_12160 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12032 screenB577900Boundary12160 screenB577900Rows12032_12160 :=
  screenB577900Block12032_12096.append screenB577900Block12096_12160

def screenB577900Rows12160_12224 : List CellEndpoint := screenB577900Rows12160_12192++screenB577900Rows12192_12224
theorem screenB577900Block12160_12224 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12160 screenB577900Boundary12224 screenB577900Rows12160_12224 :=
  screenB577900Block12160_12192.append screenB577900Block12192_12224

def screenB577900Rows12224_12288 : List CellEndpoint := screenB577900Rows12224_12256++screenB577900Rows12256_12288
theorem screenB577900Block12224_12288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12224 screenB577900Boundary12288 screenB577900Rows12224_12288 :=
  screenB577900Block12224_12256.append screenB577900Block12256_12288

def screenB577900Rows12160_12288 : List CellEndpoint := screenB577900Rows12160_12224++screenB577900Rows12224_12288
theorem screenB577900Block12160_12288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12160 screenB577900Boundary12288 screenB577900Rows12160_12288 :=
  screenB577900Block12160_12224.append screenB577900Block12224_12288

def screenB577900Rows12032_12288 : List CellEndpoint := screenB577900Rows12032_12160++screenB577900Rows12160_12288
theorem screenB577900Block12032_12288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12032 screenB577900Boundary12288 screenB577900Rows12032_12288 :=
  screenB577900Block12032_12160.append screenB577900Block12160_12288

def screenB577900Rows11776_12288 : List CellEndpoint := screenB577900Rows11776_12032++screenB577900Rows12032_12288
theorem screenB577900Block11776_12288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11776 screenB577900Boundary12288 screenB577900Rows11776_12288 :=
  screenB577900Block11776_12032.append screenB577900Block12032_12288

def screenB577900Rows11264_12288 : List CellEndpoint := screenB577900Rows11264_11776++screenB577900Rows11776_12288
theorem screenB577900Block11264_12288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary11264 screenB577900Boundary12288 screenB577900Rows11264_12288 :=
  screenB577900Block11264_11776.append screenB577900Block11776_12288

end V8.RealModel.ScreenGrid
