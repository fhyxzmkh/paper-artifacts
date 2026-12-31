import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows07680_07712 : List CellEndpoint := [
  ⟨3475318,3760780⟩,
  ⟨3475247,3760715⟩,
  ⟨3475177,3760650⟩,
  ⟨3475106,3760585⟩,
  ⟨3475036,3760520⟩,
  ⟨3474965,3760455⟩,
  ⟨3474895,3760389⟩,
  ⟨3474824,3760324⟩,
  ⟨3474754,3760259⟩,
  ⟨3474683,3760194⟩,
  ⟨3474613,3760129⟩,
  ⟨3474543,3760064⟩,
  ⟨3474472,3759999⟩,
  ⟨3474402,3759934⟩,
  ⟨3474331,3759869⟩,
  ⟨3474261,3759804⟩,
  ⟨3474191,3759739⟩,
  ⟨3474120,3759674⟩,
  ⟨3474050,3759609⟩,
  ⟨3473979,3759544⟩,
  ⟨3473909,3759479⟩,
  ⟨3473839,3759414⟩,
  ⟨3473768,3759349⟩,
  ⟨3473698,3759284⟩,
  ⟨3473628,3759219⟩,
  ⟨3473557,3759154⟩,
  ⟨3473487,3759089⟩,
  ⟨3473417,3759024⟩,
  ⟨3473346,3758959⟩,
  ⟨3473276,3758894⟩,
  ⟨3473206,3758829⟩,
  ⟨3473135,3758765⟩
]

theorem screenA125000Block07680_07712 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07680 screenA125000Boundary07712 screenA125000Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7680 screenA125000Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07712_07744 : List CellEndpoint := [
  ⟨3473065,3758700⟩,
  ⟨3472995,3758635⟩,
  ⟨3472925,3758570⟩,
  ⟨3472854,3758505⟩,
  ⟨3472784,3758440⟩,
  ⟨3472714,3758375⟩,
  ⟨3472644,3758310⟩,
  ⟨3472573,3758246⟩,
  ⟨3472503,3758181⟩,
  ⟨3472433,3758116⟩,
  ⟨3472363,3758051⟩,
  ⟨3472292,3757986⟩,
  ⟨3472222,3757921⟩,
  ⟨3472152,3757857⟩,
  ⟨3472082,3757792⟩,
  ⟨3472012,3757727⟩,
  ⟨3471942,3757662⟩,
  ⟨3471871,3757597⟩,
  ⟨3471801,3757533⟩,
  ⟨3471731,3757468⟩,
  ⟨3471661,3757403⟩,
  ⟨3471591,3757338⟩,
  ⟨3471521,3757274⟩,
  ⟨3471451,3757209⟩,
  ⟨3471380,3757144⟩,
  ⟨3471310,3757080⟩,
  ⟨3471240,3757015⟩,
  ⟨3471170,3756950⟩,
  ⟨3471100,3756885⟩,
  ⟨3471030,3756821⟩,
  ⟨3470960,3756756⟩,
  ⟨3470890,3756691⟩
]

theorem screenA125000Block07712_07744 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07712 screenA125000Boundary07744 screenA125000Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7712 screenA125000Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07744_07776 : List CellEndpoint := [
  ⟨3470820,3756627⟩,
  ⟨3470750,3756562⟩,
  ⟨3470680,3756497⟩,
  ⟨3470610,3756433⟩,
  ⟨3470540,3756368⟩,
  ⟨3470470,3756304⟩,
  ⟨3470400,3756239⟩,
  ⟨3470330,3756174⟩,
  ⟨3470260,3756110⟩,
  ⟨3470190,3756045⟩,
  ⟨3470120,3755980⟩,
  ⟨3470050,3755916⟩,
  ⟨3469980,3755851⟩,
  ⟨3469910,3755787⟩,
  ⟨3469840,3755722⟩,
  ⟨3469770,3755658⟩,
  ⟨3469700,3755593⟩,
  ⟨3469630,3755529⟩,
  ⟨3469560,3755464⟩,
  ⟨3469490,3755399⟩,
  ⟨3469421,3755335⟩,
  ⟨3469351,3755270⟩,
  ⟨3469281,3755206⟩,
  ⟨3469211,3755141⟩,
  ⟨3469141,3755077⟩,
  ⟨3469071,3755012⟩,
  ⟨3469001,3754948⟩,
  ⟨3468931,3754884⟩,
  ⟨3468862,3754819⟩,
  ⟨3468792,3754755⟩,
  ⟨3468722,3754690⟩,
  ⟨3468652,3754626⟩
]

theorem screenA125000Block07744_07776 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07744 screenA125000Boundary07776 screenA125000Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7744 screenA125000Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07776_07808 : List CellEndpoint := [
  ⟨3468582,3754561⟩,
  ⟨3468513,3754497⟩,
  ⟨3468443,3754432⟩,
  ⟨3468373,3754368⟩,
  ⟨3468303,3754304⟩,
  ⟨3468233,3754239⟩,
  ⟨3468164,3754175⟩,
  ⟨3468094,3754111⟩,
  ⟨3468024,3754046⟩,
  ⟨3467954,3753982⟩,
  ⟨3467885,3753917⟩,
  ⟨3467815,3753853⟩,
  ⟨3467745,3753789⟩,
  ⟨3467675,3753724⟩,
  ⟨3467606,3753660⟩,
  ⟨3467536,3753596⟩,
  ⟨3467466,3753531⟩,
  ⟨3467397,3753467⟩,
  ⟨3467327,3753403⟩,
  ⟨3467257,3753339⟩,
  ⟨3467188,3753274⟩,
  ⟨3467118,3753210⟩,
  ⟨3467048,3753146⟩,
  ⟨3466979,3753081⟩,
  ⟨3466909,3753017⟩,
  ⟨3466839,3752953⟩,
  ⟨3466770,3752889⟩,
  ⟨3466700,3752824⟩,
  ⟨3466631,3752760⟩,
  ⟨3466561,3752696⟩,
  ⟨3466491,3752632⟩,
  ⟨3466422,3752568⟩
]

theorem screenA125000Block07776_07808 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07776 screenA125000Boundary07808 screenA125000Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7776 screenA125000Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07808_07840 : List CellEndpoint := [
  ⟨3466352,3752503⟩,
  ⟨3466283,3752439⟩,
  ⟨3466213,3752375⟩,
  ⟨3466144,3752311⟩,
  ⟨3466074,3752247⟩,
  ⟨3466005,3752183⟩,
  ⟨3465935,3752118⟩,
  ⟨3465866,3752054⟩,
  ⟨3465796,3751990⟩,
  ⟨3465726,3751926⟩,
  ⟨3465657,3751862⟩,
  ⟨3465588,3751798⟩,
  ⟨3465518,3751734⟩,
  ⟨3465449,3751670⟩,
  ⟨3465379,3751605⟩,
  ⟨3465310,3751541⟩,
  ⟨3465240,3751477⟩,
  ⟨3465171,3751413⟩,
  ⟨3465101,3751349⟩,
  ⟨3465032,3751285⟩,
  ⟨3464962,3751221⟩,
  ⟨3464893,3751157⟩,
  ⟨3464824,3751093⟩,
  ⟨3464754,3751029⟩,
  ⟨3464685,3750965⟩,
  ⟨3464615,3750901⟩,
  ⟨3464546,3750837⟩,
  ⟨3464477,3750773⟩,
  ⟨3464407,3750709⟩,
  ⟨3464338,3750645⟩,
  ⟨3464269,3750581⟩,
  ⟨3464199,3750517⟩
]

theorem screenA125000Block07808_07840 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07808 screenA125000Boundary07840 screenA125000Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7808 screenA125000Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07840_07872 : List CellEndpoint := [
  ⟨3464130,3750453⟩,
  ⟨3464061,3750389⟩,
  ⟨3463991,3750325⟩,
  ⟨3463922,3750261⟩,
  ⟨3463853,3750197⟩,
  ⟨3463783,3750133⟩,
  ⟨3463714,3750069⟩,
  ⟨3463645,3750005⟩,
  ⟨3463575,3749941⟩,
  ⟨3463506,3749878⟩,
  ⟨3463437,3749814⟩,
  ⟨3463368,3749750⟩,
  ⟨3463298,3749686⟩,
  ⟨3463229,3749622⟩,
  ⟨3463160,3749558⟩,
  ⟨3463091,3749494⟩,
  ⟨3463021,3749430⟩,
  ⟨3462952,3749367⟩,
  ⟨3462883,3749303⟩,
  ⟨3462814,3749239⟩,
  ⟨3462745,3749175⟩,
  ⟨3462675,3749111⟩,
  ⟨3462606,3749047⟩,
  ⟨3462537,3748984⟩,
  ⟨3462468,3748920⟩,
  ⟨3462399,3748856⟩,
  ⟨3462329,3748792⟩,
  ⟨3462260,3748729⟩,
  ⟨3462191,3748665⟩,
  ⟨3462122,3748601⟩,
  ⟨3462053,3748537⟩,
  ⟨3461984,3748474⟩
]

theorem screenA125000Block07840_07872 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07840 screenA125000Boundary07872 screenA125000Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7840 screenA125000Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07872_07904 : List CellEndpoint := [
  ⟨3461915,3748410⟩,
  ⟨3461846,3748346⟩,
  ⟨3461777,3748282⟩,
  ⟨3461707,3748219⟩,
  ⟨3461638,3748155⟩,
  ⟨3461569,3748091⟩,
  ⟨3461500,3748028⟩,
  ⟨3461431,3747964⟩,
  ⟨3461362,3747900⟩,
  ⟨3461293,3747836⟩,
  ⟨3461224,3747773⟩,
  ⟨3461155,3747709⟩,
  ⟨3461086,3747645⟩,
  ⟨3461017,3747582⟩,
  ⟨3460948,3747518⟩,
  ⟨3460879,3747455⟩,
  ⟨3460810,3747391⟩,
  ⟨3460741,3747327⟩,
  ⟨3460672,3747264⟩,
  ⟨3460603,3747200⟩,
  ⟨3460534,3747137⟩,
  ⟨3460465,3747073⟩,
  ⟨3460396,3747009⟩,
  ⟨3460327,3746946⟩,
  ⟨3460258,3746882⟩,
  ⟨3460189,3746819⟩,
  ⟨3460120,3746755⟩,
  ⟨3460051,3746692⟩,
  ⟨3459982,3746628⟩,
  ⟨3459914,3746564⟩,
  ⟨3459845,3746501⟩,
  ⟨3459776,3746437⟩
]

theorem screenA125000Block07872_07904 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07872 screenA125000Boundary07904 screenA125000Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7872 screenA125000Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07904_07936 : List CellEndpoint := [
  ⟨3459707,3746374⟩,
  ⟨3459638,3746310⟩,
  ⟨3459569,3746247⟩,
  ⟨3459500,3746183⟩,
  ⟨3459431,3746120⟩,
  ⟨3459363,3746056⟩,
  ⟨3459294,3745993⟩,
  ⟨3459225,3745930⟩,
  ⟨3459156,3745866⟩,
  ⟨3459087,3745803⟩,
  ⟨3459019,3745739⟩,
  ⟨3458950,3745676⟩,
  ⟨3458881,3745612⟩,
  ⟨3458812,3745549⟩,
  ⟨3458743,3745486⟩,
  ⟨3458675,3745422⟩,
  ⟨3458606,3745359⟩,
  ⟨3458537,3745295⟩,
  ⟨3458468,3745232⟩,
  ⟨3458400,3745169⟩,
  ⟨3458331,3745105⟩,
  ⟨3458262,3745042⟩,
  ⟨3458193,3744979⟩,
  ⟨3458125,3744915⟩,
  ⟨3458056,3744852⟩,
  ⟨3457987,3744788⟩,
  ⟨3457919,3744725⟩,
  ⟨3457850,3744662⟩,
  ⟨3457781,3744599⟩,
  ⟨3457712,3744535⟩,
  ⟨3457644,3744472⟩,
  ⟨3457575,3744409⟩
]

theorem screenA125000Block07904_07936 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07904 screenA125000Boundary07936 screenA125000Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7904 screenA125000Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07936_07968 : List CellEndpoint := [
  ⟨3457507,3744345⟩,
  ⟨3457438,3744282⟩,
  ⟨3457369,3744219⟩,
  ⟨3457301,3744156⟩,
  ⟨3457232,3744092⟩,
  ⟨3457163,3744029⟩,
  ⟨3457095,3743966⟩,
  ⟨3457026,3743903⟩,
  ⟨3456958,3743839⟩,
  ⟨3456889,3743776⟩,
  ⟨3456820,3743713⟩,
  ⟨3456752,3743650⟩,
  ⟨3456683,3743586⟩,
  ⟨3456615,3743523⟩,
  ⟨3456546,3743460⟩,
  ⟨3456478,3743397⟩,
  ⟨3456409,3743334⟩,
  ⟨3456340,3743271⟩,
  ⟨3456272,3743207⟩,
  ⟨3456203,3743144⟩,
  ⟨3456135,3743081⟩,
  ⟨3456066,3743018⟩,
  ⟨3455998,3742955⟩,
  ⟨3455929,3742892⟩,
  ⟨3455861,3742829⟩,
  ⟨3455792,3742766⟩,
  ⟨3455724,3742702⟩,
  ⟨3455655,3742639⟩,
  ⟨3455587,3742576⟩,
  ⟨3455519,3742513⟩,
  ⟨3455450,3742450⟩,
  ⟨3455382,3742387⟩
]

theorem screenA125000Block07936_07968 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07936 screenA125000Boundary07968 screenA125000Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7936 screenA125000Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07968_08000 : List CellEndpoint := [
  ⟨3455313,3742324⟩,
  ⟨3455245,3742261⟩,
  ⟨3455176,3742198⟩,
  ⟨3455108,3742135⟩,
  ⟨3455040,3742072⟩,
  ⟨3454971,3742009⟩,
  ⟨3454903,3741946⟩,
  ⟨3454834,3741883⟩,
  ⟨3454766,3741820⟩,
  ⟨3454698,3741757⟩,
  ⟨3454629,3741694⟩,
  ⟨3454561,3741631⟩,
  ⟨3454493,3741568⟩,
  ⟨3454424,3741505⟩,
  ⟨3454356,3741442⟩,
  ⟨3454288,3741379⟩,
  ⟨3454219,3741316⟩,
  ⟨3454151,3741253⟩,
  ⟨3454083,3741190⟩,
  ⟨3454014,3741127⟩,
  ⟨3453946,3741064⟩,
  ⟨3453878,3741001⟩,
  ⟨3453810,3740938⟩,
  ⟨3453741,3740875⟩,
  ⟨3453673,3740813⟩,
  ⟨3453605,3740750⟩,
  ⟨3453537,3740687⟩,
  ⟨3453468,3740624⟩,
  ⟨3453400,3740561⟩,
  ⟨3453332,3740498⟩,
  ⟨3453264,3740435⟩,
  ⟨3453195,3740373⟩
]

theorem screenA125000Block07968_08000 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07968 screenA125000Boundary08000 screenA125000Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 7968 screenA125000Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08000_08032 : List CellEndpoint := [
  ⟨3453127,3740310⟩,
  ⟨3453059,3740247⟩,
  ⟨3452991,3740184⟩,
  ⟨3452923,3740121⟩,
  ⟨3452854,3740058⟩,
  ⟨3452786,3739996⟩,
  ⟨3452718,3739933⟩,
  ⟨3452650,3739870⟩,
  ⟨3452582,3739807⟩,
  ⟨3452514,3739744⟩,
  ⟨3452446,3739682⟩,
  ⟨3452377,3739619⟩,
  ⟨3452309,3739556⟩,
  ⟨3452241,3739493⟩,
  ⟨3452173,3739431⟩,
  ⟨3452105,3739368⟩,
  ⟨3452037,3739305⟩,
  ⟨3451969,3739242⟩,
  ⟨3451901,3739180⟩,
  ⟨3451833,3739117⟩,
  ⟨3451765,3739054⟩,
  ⟨3451697,3738992⟩,
  ⟨3451629,3738929⟩,
  ⟨3451560,3738866⟩,
  ⟨3451492,3738804⟩,
  ⟨3451424,3738741⟩,
  ⟨3451356,3738678⟩,
  ⟨3451288,3738616⟩,
  ⟨3451220,3738553⟩,
  ⟨3451152,3738490⟩,
  ⟨3451084,3738428⟩,
  ⟨3451016,3738365⟩
]

theorem screenA125000Block08000_08032 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08000 screenA125000Boundary08032 screenA125000Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8000 screenA125000Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08032_08064 : List CellEndpoint := [
  ⟨3450948,3738302⟩,
  ⟨3450880,3738240⟩,
  ⟨3450812,3738177⟩,
  ⟨3450744,3738115⟩,
  ⟨3450676,3738052⟩,
  ⟨3450608,3737989⟩,
  ⟨3450541,3737927⟩,
  ⟨3450473,3737864⟩,
  ⟨3450405,3737802⟩,
  ⟨3450337,3737739⟩,
  ⟨3450269,3737677⟩,
  ⟨3450201,3737614⟩,
  ⟨3450133,3737552⟩,
  ⟨3450065,3737489⟩,
  ⟨3449997,3737427⟩,
  ⟨3449929,3737364⟩,
  ⟨3449861,3737302⟩,
  ⟨3449794,3737239⟩,
  ⟨3449726,3737177⟩,
  ⟨3449658,3737114⟩,
  ⟨3449590,3737052⟩,
  ⟨3449522,3736989⟩,
  ⟨3449454,3736927⟩,
  ⟨3449387,3736864⟩,
  ⟨3449319,3736802⟩,
  ⟨3449251,3736739⟩,
  ⟨3449183,3736677⟩,
  ⟨3449115,3736614⟩,
  ⟨3449048,3736552⟩,
  ⟨3448980,3736490⟩,
  ⟨3448912,3736427⟩,
  ⟨3448844,3736365⟩
]

theorem screenA125000Block08032_08064 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08032 screenA125000Boundary08064 screenA125000Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8032 screenA125000Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08064_08096 : List CellEndpoint := [
  ⟨3448776,3736302⟩,
  ⟨3448709,3736240⟩,
  ⟨3448641,3736178⟩,
  ⟨3448573,3736115⟩,
  ⟨3448505,3736053⟩,
  ⟨3448438,3735990⟩,
  ⟨3448370,3735928⟩,
  ⟨3448302,3735866⟩,
  ⟨3448235,3735803⟩,
  ⟨3448167,3735741⟩,
  ⟨3448099,3735679⟩,
  ⟨3448031,3735616⟩,
  ⟨3447964,3735554⟩,
  ⟨3447896,3735492⟩,
  ⟨3447828,3735429⟩,
  ⟨3447761,3735367⟩,
  ⟨3447693,3735305⟩,
  ⟨3447625,3735243⟩,
  ⟨3447558,3735180⟩,
  ⟨3447490,3735118⟩,
  ⟨3447423,3735056⟩,
  ⟨3447355,3734993⟩,
  ⟨3447287,3734931⟩,
  ⟨3447220,3734869⟩,
  ⟨3447152,3734807⟩,
  ⟨3447084,3734745⟩,
  ⟨3447017,3734682⟩,
  ⟨3446949,3734620⟩,
  ⟨3446882,3734558⟩,
  ⟨3446814,3734496⟩,
  ⟨3446747,3734433⟩,
  ⟨3446679,3734371⟩
]

theorem screenA125000Block08064_08096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08064 screenA125000Boundary08096 screenA125000Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8064 screenA125000Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08096_08128 : List CellEndpoint := [
  ⟨3446612,3734309⟩,
  ⟨3446544,3734247⟩,
  ⟨3446476,3734185⟩,
  ⟨3446409,3734123⟩,
  ⟨3446341,3734060⟩,
  ⟨3446274,3733998⟩,
  ⟨3446206,3733936⟩,
  ⟨3446139,3733874⟩,
  ⟨3446071,3733812⟩,
  ⟨3446004,3733750⟩,
  ⟨3445936,3733688⟩,
  ⟨3445869,3733626⟩,
  ⟨3445802,3733563⟩,
  ⟨3445734,3733501⟩,
  ⟨3445667,3733439⟩,
  ⟨3445599,3733377⟩,
  ⟨3445532,3733315⟩,
  ⟨3445464,3733253⟩,
  ⟨3445397,3733191⟩,
  ⟨3445329,3733129⟩,
  ⟨3445262,3733067⟩,
  ⟨3445195,3733005⟩,
  ⟨3445127,3732943⟩,
  ⟨3445060,3732881⟩,
  ⟨3444993,3732819⟩,
  ⟨3444925,3732757⟩,
  ⟨3444858,3732695⟩,
  ⟨3444790,3732633⟩,
  ⟨3444723,3732571⟩,
  ⟨3444656,3732509⟩,
  ⟨3444588,3732447⟩,
  ⟨3444521,3732385⟩
]

theorem screenA125000Block08096_08128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08096 screenA125000Boundary08128 screenA125000Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8096 screenA125000Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08128_08160 : List CellEndpoint := [
  ⟨3444454,3732323⟩,
  ⟨3444386,3732261⟩,
  ⟨3444319,3732199⟩,
  ⟨3444252,3732137⟩,
  ⟨3444184,3732075⟩,
  ⟨3444117,3732013⟩,
  ⟨3444050,3731951⟩,
  ⟨3443982,3731889⟩,
  ⟨3443915,3731827⟩,
  ⟨3443848,3731765⟩,
  ⟨3443781,3731704⟩,
  ⟨3443713,3731642⟩,
  ⟨3443646,3731580⟩,
  ⟨3443579,3731518⟩,
  ⟨3443512,3731456⟩,
  ⟨3443444,3731394⟩,
  ⟨3443377,3731332⟩,
  ⟨3443310,3731270⟩,
  ⟨3443243,3731209⟩,
  ⟨3443176,3731147⟩,
  ⟨3443108,3731085⟩,
  ⟨3443041,3731023⟩,
  ⟨3442974,3730961⟩,
  ⟨3442907,3730899⟩,
  ⟨3442840,3730838⟩,
  ⟨3442773,3730776⟩,
  ⟨3442705,3730714⟩,
  ⟨3442638,3730652⟩,
  ⟨3442571,3730590⟩,
  ⟨3442504,3730529⟩,
  ⟨3442437,3730467⟩,
  ⟨3442370,3730405⟩
]

theorem screenA125000Block08128_08160 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08128 screenA125000Boundary08160 screenA125000Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8128 screenA125000Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08160_08192 : List CellEndpoint := [
  ⟨3442303,3730343⟩,
  ⟨3442236,3730282⟩,
  ⟨3442168,3730220⟩,
  ⟨3442101,3730158⟩,
  ⟨3442034,3730096⟩,
  ⟨3441967,3730035⟩,
  ⟨3441900,3729973⟩,
  ⟨3441833,3729911⟩,
  ⟨3441766,3729850⟩,
  ⟨3441699,3729788⟩,
  ⟨3441632,3729726⟩,
  ⟨3441565,3729665⟩,
  ⟨3441498,3729603⟩,
  ⟨3441431,3729541⟩,
  ⟨3441364,3729480⟩,
  ⟨3441297,3729418⟩,
  ⟨3441230,3729356⟩,
  ⟨3441163,3729295⟩,
  ⟨3441096,3729233⟩,
  ⟨3441029,3729171⟩,
  ⟨3440962,3729110⟩,
  ⟨3440895,3729048⟩,
  ⟨3440828,3728987⟩,
  ⟨3440761,3728925⟩,
  ⟨3440694,3728863⟩,
  ⟨3440627,3728802⟩,
  ⟨3440560,3728740⟩,
  ⟨3440493,3728679⟩,
  ⟨3440426,3728617⟩,
  ⟨3440359,3728555⟩,
  ⟨3440292,3728494⟩,
  ⟨3440225,3728432⟩
]

theorem screenA125000Block08160_08192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08160 screenA125000Boundary08192 screenA125000Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8160 screenA125000Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows07680_07744 : List CellEndpoint := screenA125000Rows07680_07712++screenA125000Rows07712_07744
theorem screenA125000Block07680_07744 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07680 screenA125000Boundary07744 screenA125000Rows07680_07744 :=
  screenA125000Block07680_07712.append screenA125000Block07712_07744

def screenA125000Rows07744_07808 : List CellEndpoint := screenA125000Rows07744_07776++screenA125000Rows07776_07808
theorem screenA125000Block07744_07808 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07744 screenA125000Boundary07808 screenA125000Rows07744_07808 :=
  screenA125000Block07744_07776.append screenA125000Block07776_07808

def screenA125000Rows07680_07808 : List CellEndpoint := screenA125000Rows07680_07744++screenA125000Rows07744_07808
theorem screenA125000Block07680_07808 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07680 screenA125000Boundary07808 screenA125000Rows07680_07808 :=
  screenA125000Block07680_07744.append screenA125000Block07744_07808

def screenA125000Rows07808_07872 : List CellEndpoint := screenA125000Rows07808_07840++screenA125000Rows07840_07872
theorem screenA125000Block07808_07872 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07808 screenA125000Boundary07872 screenA125000Rows07808_07872 :=
  screenA125000Block07808_07840.append screenA125000Block07840_07872

def screenA125000Rows07872_07936 : List CellEndpoint := screenA125000Rows07872_07904++screenA125000Rows07904_07936
theorem screenA125000Block07872_07936 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07872 screenA125000Boundary07936 screenA125000Rows07872_07936 :=
  screenA125000Block07872_07904.append screenA125000Block07904_07936

def screenA125000Rows07808_07936 : List CellEndpoint := screenA125000Rows07808_07872++screenA125000Rows07872_07936
theorem screenA125000Block07808_07936 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07808 screenA125000Boundary07936 screenA125000Rows07808_07936 :=
  screenA125000Block07808_07872.append screenA125000Block07872_07936

def screenA125000Rows07680_07936 : List CellEndpoint := screenA125000Rows07680_07808++screenA125000Rows07808_07936
theorem screenA125000Block07680_07936 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07680 screenA125000Boundary07936 screenA125000Rows07680_07936 :=
  screenA125000Block07680_07808.append screenA125000Block07808_07936

def screenA125000Rows07936_08000 : List CellEndpoint := screenA125000Rows07936_07968++screenA125000Rows07968_08000
theorem screenA125000Block07936_08000 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07936 screenA125000Boundary08000 screenA125000Rows07936_08000 :=
  screenA125000Block07936_07968.append screenA125000Block07968_08000

def screenA125000Rows08000_08064 : List CellEndpoint := screenA125000Rows08000_08032++screenA125000Rows08032_08064
theorem screenA125000Block08000_08064 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08000 screenA125000Boundary08064 screenA125000Rows08000_08064 :=
  screenA125000Block08000_08032.append screenA125000Block08032_08064

def screenA125000Rows07936_08064 : List CellEndpoint := screenA125000Rows07936_08000++screenA125000Rows08000_08064
theorem screenA125000Block07936_08064 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07936 screenA125000Boundary08064 screenA125000Rows07936_08064 :=
  screenA125000Block07936_08000.append screenA125000Block08000_08064

def screenA125000Rows08064_08128 : List CellEndpoint := screenA125000Rows08064_08096++screenA125000Rows08096_08128
theorem screenA125000Block08064_08128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08064 screenA125000Boundary08128 screenA125000Rows08064_08128 :=
  screenA125000Block08064_08096.append screenA125000Block08096_08128

def screenA125000Rows08128_08192 : List CellEndpoint := screenA125000Rows08128_08160++screenA125000Rows08160_08192
theorem screenA125000Block08128_08192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08128 screenA125000Boundary08192 screenA125000Rows08128_08192 :=
  screenA125000Block08128_08160.append screenA125000Block08160_08192

def screenA125000Rows08064_08192 : List CellEndpoint := screenA125000Rows08064_08128++screenA125000Rows08128_08192
theorem screenA125000Block08064_08192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08064 screenA125000Boundary08192 screenA125000Rows08064_08192 :=
  screenA125000Block08064_08128.append screenA125000Block08128_08192

def screenA125000Rows07936_08192 : List CellEndpoint := screenA125000Rows07936_08064++screenA125000Rows08064_08192
theorem screenA125000Block07936_08192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07936 screenA125000Boundary08192 screenA125000Rows07936_08192 :=
  screenA125000Block07936_08064.append screenA125000Block08064_08192

def screenA125000Rows07680_08192 : List CellEndpoint := screenA125000Rows07680_07936++screenA125000Rows07936_08192
theorem screenA125000Block07680_08192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07680 screenA125000Boundary08192 screenA125000Rows07680_08192 :=
  screenA125000Block07680_07936.append screenA125000Block07936_08192

end V8.RealModel.ScreenGrid
