import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows13312_13344 : List CellEndpoint := [
  ⟨3123843,3442506⟩,
  ⟨3123797,3442465⟩,
  ⟨3123751,3442425⟩,
  ⟨3123704,3442384⟩,
  ⟨3123658,3442343⟩,
  ⟨3123611,3442303⟩,
  ⟨3123565,3442262⟩,
  ⟨3123519,3442222⟩,
  ⟨3123472,3442181⟩,
  ⟨3123426,3442140⟩,
  ⟨3123379,3442100⟩,
  ⟨3123333,3442059⟩,
  ⟨3123287,3442019⟩,
  ⟨3123240,3441978⟩,
  ⟨3123194,3441937⟩,
  ⟨3123147,3441897⟩,
  ⟨3123101,3441856⟩,
  ⟨3123055,3441816⟩,
  ⟨3123008,3441775⟩,
  ⟨3122962,3441734⟩,
  ⟨3122916,3441694⟩,
  ⟨3122869,3441653⟩,
  ⟨3122823,3441613⟩,
  ⟨3122777,3441572⟩,
  ⟨3122730,3441531⟩,
  ⟨3122684,3441491⟩,
  ⟨3122637,3441450⟩,
  ⟨3122591,3441410⟩,
  ⟨3122545,3441369⟩,
  ⟨3122498,3441329⟩,
  ⟨3122452,3441288⟩,
  ⟨3122406,3441248⟩
]

theorem screenA111900Block13312_13344 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13312 screenA111900Boundary13344 screenA111900Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13312 screenA111900Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13344_13376 : List CellEndpoint := [
  ⟨3122359,3441207⟩,
  ⟨3122313,3441166⟩,
  ⟨3122267,3441126⟩,
  ⟨3122220,3441085⟩,
  ⟨3122174,3441045⟩,
  ⟨3122128,3441004⟩,
  ⟨3122081,3440964⟩,
  ⟨3122035,3440923⟩,
  ⟨3121989,3440883⟩,
  ⟨3121943,3440842⟩,
  ⟨3121896,3440802⟩,
  ⟨3121850,3440761⟩,
  ⟨3121804,3440721⟩,
  ⟨3121757,3440680⟩,
  ⟨3121711,3440639⟩,
  ⟨3121665,3440599⟩,
  ⟨3121618,3440558⟩,
  ⟨3121572,3440518⟩,
  ⟨3121526,3440477⟩,
  ⟨3121480,3440437⟩,
  ⟨3121433,3440396⟩,
  ⟨3121387,3440356⟩,
  ⟨3121341,3440315⟩,
  ⟨3121294,3440275⟩,
  ⟨3121248,3440234⟩,
  ⟨3121202,3440194⟩,
  ⟨3121156,3440153⟩,
  ⟨3121109,3440113⟩,
  ⟨3121063,3440073⟩,
  ⟨3121017,3440032⟩,
  ⟨3120971,3439992⟩,
  ⟨3120924,3439951⟩
]

theorem screenA111900Block13344_13376 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13344 screenA111900Boundary13376 screenA111900Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13344 screenA111900Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13376_13408 : List CellEndpoint := [
  ⟨3120878,3439911⟩,
  ⟨3120832,3439870⟩,
  ⟨3120786,3439830⟩,
  ⟨3120739,3439789⟩,
  ⟨3120693,3439749⟩,
  ⟨3120647,3439708⟩,
  ⟨3120601,3439668⟩,
  ⟨3120554,3439627⟩,
  ⟨3120508,3439587⟩,
  ⟨3120462,3439547⟩,
  ⟨3120416,3439506⟩,
  ⟨3120369,3439466⟩,
  ⟨3120323,3439425⟩,
  ⟨3120277,3439385⟩,
  ⟨3120231,3439344⟩,
  ⟨3120185,3439304⟩,
  ⟨3120138,3439263⟩,
  ⟨3120092,3439223⟩,
  ⟨3120046,3439183⟩,
  ⟨3120000,3439142⟩,
  ⟨3119954,3439102⟩,
  ⟨3119907,3439061⟩,
  ⟨3119861,3439021⟩,
  ⟨3119815,3438981⟩,
  ⟨3119769,3438940⟩,
  ⟨3119723,3438900⟩,
  ⟨3119676,3438859⟩,
  ⟨3119630,3438819⟩,
  ⟨3119584,3438779⟩,
  ⟨3119538,3438738⟩,
  ⟨3119492,3438698⟩,
  ⟨3119445,3438657⟩
]

theorem screenA111900Block13376_13408 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13376 screenA111900Boundary13408 screenA111900Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13376 screenA111900Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13408_13440 : List CellEndpoint := [
  ⟨3119399,3438617⟩,
  ⟨3119353,3438577⟩,
  ⟨3119307,3438536⟩,
  ⟨3119261,3438496⟩,
  ⟨3119215,3438455⟩,
  ⟨3119168,3438415⟩,
  ⟨3119122,3438375⟩,
  ⟨3119076,3438334⟩,
  ⟨3119030,3438294⟩,
  ⟨3118984,3438254⟩,
  ⟨3118938,3438213⟩,
  ⟨3118892,3438173⟩,
  ⟨3118845,3438133⟩,
  ⟨3118799,3438092⟩,
  ⟨3118753,3438052⟩,
  ⟨3118707,3438011⟩,
  ⟨3118661,3437971⟩,
  ⟨3118615,3437931⟩,
  ⟨3118569,3437890⟩,
  ⟨3118523,3437850⟩,
  ⟨3118476,3437810⟩,
  ⟨3118430,3437769⟩,
  ⟨3118384,3437729⟩,
  ⟨3118338,3437689⟩,
  ⟨3118292,3437648⟩,
  ⟨3118246,3437608⟩,
  ⟨3118200,3437568⟩,
  ⟨3118154,3437528⟩,
  ⟨3118108,3437487⟩,
  ⟨3118061,3437447⟩,
  ⟨3118015,3437407⟩,
  ⟨3117969,3437366⟩
]

theorem screenA111900Block13408_13440 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13408 screenA111900Boundary13440 screenA111900Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13408 screenA111900Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13440_13472 : List CellEndpoint := [
  ⟨3117923,3437326⟩,
  ⟨3117877,3437286⟩,
  ⟨3117831,3437245⟩,
  ⟨3117785,3437205⟩,
  ⟨3117739,3437165⟩,
  ⟨3117693,3437124⟩,
  ⟨3117647,3437084⟩,
  ⟨3117601,3437044⟩,
  ⟨3117554,3437004⟩,
  ⟨3117508,3436963⟩,
  ⟨3117462,3436923⟩,
  ⟨3117416,3436883⟩,
  ⟨3117370,3436843⟩,
  ⟨3117324,3436802⟩,
  ⟨3117278,3436762⟩,
  ⟨3117232,3436722⟩,
  ⟨3117186,3436681⟩,
  ⟨3117140,3436641⟩,
  ⟨3117094,3436601⟩,
  ⟨3117048,3436561⟩,
  ⟨3117002,3436520⟩,
  ⟨3116956,3436480⟩,
  ⟨3116910,3436440⟩,
  ⟨3116864,3436400⟩,
  ⟨3116818,3436359⟩,
  ⟨3116772,3436319⟩,
  ⟨3116726,3436279⟩,
  ⟨3116679,3436239⟩,
  ⟨3116633,3436199⟩,
  ⟨3116587,3436158⟩,
  ⟨3116541,3436118⟩,
  ⟨3116495,3436078⟩
]

theorem screenA111900Block13440_13472 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13440 screenA111900Boundary13472 screenA111900Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13440 screenA111900Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13472_13504 : List CellEndpoint := [
  ⟨3116449,3436038⟩,
  ⟨3116403,3435997⟩,
  ⟨3116357,3435957⟩,
  ⟨3116311,3435917⟩,
  ⟨3116265,3435877⟩,
  ⟨3116219,3435837⟩,
  ⟨3116173,3435796⟩,
  ⟨3116127,3435756⟩,
  ⟨3116081,3435716⟩,
  ⟨3116035,3435676⟩,
  ⟨3115989,3435636⟩,
  ⟨3115943,3435595⟩,
  ⟨3115897,3435555⟩,
  ⟨3115851,3435515⟩,
  ⟨3115805,3435475⟩,
  ⟨3115759,3435435⟩,
  ⟨3115713,3435394⟩,
  ⟨3115667,3435354⟩,
  ⟨3115622,3435314⟩,
  ⟨3115576,3435274⟩,
  ⟨3115530,3435234⟩,
  ⟨3115484,3435194⟩,
  ⟨3115438,3435153⟩,
  ⟨3115392,3435113⟩,
  ⟨3115346,3435073⟩,
  ⟨3115300,3435033⟩,
  ⟨3115254,3434993⟩,
  ⟨3115208,3434953⟩,
  ⟨3115162,3434912⟩,
  ⟨3115116,3434872⟩,
  ⟨3115070,3434832⟩,
  ⟨3115024,3434792⟩
]

theorem screenA111900Block13472_13504 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13472 screenA111900Boundary13504 screenA111900Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13472 screenA111900Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13504_13536 : List CellEndpoint := [
  ⟨3114978,3434752⟩,
  ⟨3114932,3434712⟩,
  ⟨3114886,3434672⟩,
  ⟨3114840,3434632⟩,
  ⟨3114794,3434591⟩,
  ⟨3114748,3434551⟩,
  ⟨3114703,3434511⟩,
  ⟨3114657,3434471⟩,
  ⟨3114611,3434431⟩,
  ⟨3114565,3434391⟩,
  ⟨3114519,3434351⟩,
  ⟨3114473,3434311⟩,
  ⟨3114427,3434270⟩,
  ⟨3114381,3434230⟩,
  ⟨3114335,3434190⟩,
  ⟨3114289,3434150⟩,
  ⟨3114243,3434110⟩,
  ⟨3114198,3434070⟩,
  ⟨3114152,3434030⟩,
  ⟨3114106,3433990⟩,
  ⟨3114060,3433950⟩,
  ⟨3114014,3433910⟩,
  ⟨3113968,3433869⟩,
  ⟨3113922,3433829⟩,
  ⟨3113876,3433789⟩,
  ⟨3113831,3433749⟩,
  ⟨3113785,3433709⟩,
  ⟨3113739,3433669⟩,
  ⟨3113693,3433629⟩,
  ⟨3113647,3433589⟩,
  ⟨3113601,3433549⟩,
  ⟨3113555,3433509⟩
]

theorem screenA111900Block13504_13536 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13504 screenA111900Boundary13536 screenA111900Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13504 screenA111900Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13536_13568 : List CellEndpoint := [
  ⟨3113509,3433469⟩,
  ⟨3113464,3433429⟩,
  ⟨3113418,3433389⟩,
  ⟨3113372,3433349⟩,
  ⟨3113326,3433309⟩,
  ⟨3113280,3433269⟩,
  ⟨3113234,3433229⟩,
  ⟨3113189,3433188⟩,
  ⟨3113143,3433148⟩,
  ⟨3113097,3433108⟩,
  ⟨3113051,3433068⟩,
  ⟨3113005,3433028⟩,
  ⟨3112959,3432988⟩,
  ⟨3112914,3432948⟩,
  ⟨3112868,3432908⟩,
  ⟨3112822,3432868⟩,
  ⟨3112776,3432828⟩,
  ⟨3112730,3432788⟩,
  ⟨3112685,3432748⟩,
  ⟨3112639,3432708⟩,
  ⟨3112593,3432668⟩,
  ⟨3112547,3432628⟩,
  ⟨3112501,3432588⟩,
  ⟨3112456,3432548⟩,
  ⟨3112410,3432508⟩,
  ⟨3112364,3432468⟩,
  ⟨3112318,3432428⟩,
  ⟨3112272,3432388⟩,
  ⟨3112227,3432348⟩,
  ⟨3112181,3432308⟩,
  ⟨3112135,3432268⟩,
  ⟨3112089,3432228⟩
]

theorem screenA111900Block13536_13568 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13536 screenA111900Boundary13568 screenA111900Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13536 screenA111900Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13568_13600 : List CellEndpoint := [
  ⟨3112043,3432188⟩,
  ⟨3111998,3432148⟩,
  ⟨3111952,3432108⟩,
  ⟨3111906,3432068⟩,
  ⟨3111860,3432028⟩,
  ⟨3111815,3431988⟩,
  ⟨3111769,3431949⟩,
  ⟨3111723,3431909⟩,
  ⟨3111677,3431869⟩,
  ⟨3111632,3431829⟩,
  ⟨3111586,3431789⟩,
  ⟨3111540,3431749⟩,
  ⟨3111494,3431709⟩,
  ⟨3111449,3431669⟩,
  ⟨3111403,3431629⟩,
  ⟨3111357,3431589⟩,
  ⟨3111311,3431549⟩,
  ⟨3111266,3431509⟩,
  ⟨3111220,3431469⟩,
  ⟨3111174,3431429⟩,
  ⟨3111128,3431389⟩,
  ⟨3111083,3431349⟩,
  ⟨3111037,3431309⟩,
  ⟨3110991,3431270⟩,
  ⟨3110946,3431230⟩,
  ⟨3110900,3431190⟩,
  ⟨3110854,3431150⟩,
  ⟨3110808,3431110⟩,
  ⟨3110763,3431070⟩,
  ⟨3110717,3431030⟩,
  ⟨3110671,3430990⟩,
  ⟨3110626,3430950⟩
]

theorem screenA111900Block13568_13600 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13568 screenA111900Boundary13600 screenA111900Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13568 screenA111900Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13600_13632 : List CellEndpoint := [
  ⟨3110580,3430910⟩,
  ⟨3110534,3430871⟩,
  ⟨3110488,3430831⟩,
  ⟨3110443,3430791⟩,
  ⟨3110397,3430751⟩,
  ⟨3110351,3430711⟩,
  ⟨3110306,3430671⟩,
  ⟨3110260,3430631⟩,
  ⟨3110214,3430591⟩,
  ⟨3110169,3430551⟩,
  ⟨3110123,3430512⟩,
  ⟨3110077,3430472⟩,
  ⟨3110032,3430432⟩,
  ⟨3109986,3430392⟩,
  ⟨3109940,3430352⟩,
  ⟨3109895,3430312⟩,
  ⟨3109849,3430272⟩,
  ⟨3109803,3430233⟩,
  ⟨3109758,3430193⟩,
  ⟨3109712,3430153⟩,
  ⟨3109666,3430113⟩,
  ⟨3109621,3430073⟩,
  ⟨3109575,3430033⟩,
  ⟨3109529,3429994⟩,
  ⟨3109484,3429954⟩,
  ⟨3109438,3429914⟩,
  ⟨3109392,3429874⟩,
  ⟨3109347,3429834⟩,
  ⟨3109301,3429794⟩,
  ⟨3109255,3429755⟩,
  ⟨3109210,3429715⟩,
  ⟨3109164,3429675⟩
]

theorem screenA111900Block13600_13632 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13600 screenA111900Boundary13632 screenA111900Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13600 screenA111900Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13632_13664 : List CellEndpoint := [
  ⟨3109119,3429635⟩,
  ⟨3109073,3429595⟩,
  ⟨3109027,3429556⟩,
  ⟨3108982,3429516⟩,
  ⟨3108936,3429476⟩,
  ⟨3108890,3429436⟩,
  ⟨3108845,3429396⟩,
  ⟨3108799,3429357⟩,
  ⟨3108754,3429317⟩,
  ⟨3108708,3429277⟩,
  ⟨3108662,3429237⟩,
  ⟨3108617,3429197⟩,
  ⟨3108571,3429158⟩,
  ⟨3108526,3429118⟩,
  ⟨3108480,3429078⟩,
  ⟨3108434,3429038⟩,
  ⟨3108389,3428998⟩,
  ⟨3108343,3428959⟩,
  ⟨3108298,3428919⟩,
  ⟨3108252,3428879⟩,
  ⟨3108207,3428839⟩,
  ⟨3108161,3428800⟩,
  ⟨3108115,3428760⟩,
  ⟨3108070,3428720⟩,
  ⟨3108024,3428680⟩,
  ⟨3107979,3428641⟩,
  ⟨3107933,3428601⟩,
  ⟨3107888,3428561⟩,
  ⟨3107842,3428521⟩,
  ⟨3107796,3428482⟩,
  ⟨3107751,3428442⟩,
  ⟨3107705,3428402⟩
]

theorem screenA111900Block13632_13664 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13632 screenA111900Boundary13664 screenA111900Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13632 screenA111900Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13664_13696 : List CellEndpoint := [
  ⟨3107660,3428362⟩,
  ⟨3107614,3428323⟩,
  ⟨3107569,3428283⟩,
  ⟨3107523,3428243⟩,
  ⟨3107478,3428204⟩,
  ⟨3107432,3428164⟩,
  ⟨3107387,3428124⟩,
  ⟨3107341,3428084⟩,
  ⟨3107296,3428045⟩,
  ⟨3107250,3428005⟩,
  ⟨3107205,3427965⟩,
  ⟨3107159,3427926⟩,
  ⟨3107113,3427886⟩,
  ⟨3107068,3427846⟩,
  ⟨3107022,3427806⟩,
  ⟨3106977,3427767⟩,
  ⟨3106931,3427727⟩,
  ⟨3106886,3427687⟩,
  ⟨3106840,3427648⟩,
  ⟨3106795,3427608⟩,
  ⟨3106749,3427568⟩,
  ⟨3106704,3427529⟩,
  ⟨3106658,3427489⟩,
  ⟨3106613,3427449⟩,
  ⟨3106567,3427410⟩,
  ⟨3106522,3427370⟩,
  ⟨3106477,3427330⟩,
  ⟨3106431,3427291⟩,
  ⟨3106386,3427251⟩,
  ⟨3106340,3427211⟩,
  ⟨3106295,3427172⟩,
  ⟨3106249,3427132⟩
]

theorem screenA111900Block13664_13696 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13664 screenA111900Boundary13696 screenA111900Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13664 screenA111900Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13696_13728 : List CellEndpoint := [
  ⟨3106204,3427092⟩,
  ⟨3106158,3427053⟩,
  ⟨3106113,3427013⟩,
  ⟨3106067,3426973⟩,
  ⟨3106022,3426934⟩,
  ⟨3105976,3426894⟩,
  ⟨3105931,3426854⟩,
  ⟨3105886,3426815⟩,
  ⟨3105840,3426775⟩,
  ⟨3105795,3426735⟩,
  ⟨3105749,3426696⟩,
  ⟨3105704,3426656⟩,
  ⟨3105658,3426617⟩,
  ⟨3105613,3426577⟩,
  ⟨3105567,3426537⟩,
  ⟨3105522,3426498⟩,
  ⟨3105476,3426458⟩,
  ⟨3105431,3426419⟩,
  ⟨3105386,3426379⟩,
  ⟨3105340,3426339⟩,
  ⟨3105295,3426300⟩,
  ⟨3105249,3426260⟩,
  ⟨3105204,3426221⟩,
  ⟨3105159,3426181⟩,
  ⟨3105113,3426141⟩,
  ⟨3105068,3426102⟩,
  ⟨3105022,3426062⟩,
  ⟨3104977,3426023⟩,
  ⟨3104931,3425983⟩,
  ⟨3104886,3425943⟩,
  ⟨3104841,3425904⟩,
  ⟨3104795,3425864⟩
]

theorem screenA111900Block13696_13728 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13696 screenA111900Boundary13728 screenA111900Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13696 screenA111900Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13728_13760 : List CellEndpoint := [
  ⟨3104750,3425825⟩,
  ⟨3104704,3425785⟩,
  ⟨3104659,3425746⟩,
  ⟨3104614,3425706⟩,
  ⟨3104568,3425666⟩,
  ⟨3104523,3425627⟩,
  ⟨3104478,3425587⟩,
  ⟨3104432,3425548⟩,
  ⟨3104387,3425508⟩,
  ⟨3104341,3425469⟩,
  ⟨3104296,3425429⟩,
  ⟨3104251,3425390⟩,
  ⟨3104205,3425350⟩,
  ⟨3104160,3425310⟩,
  ⟨3104115,3425271⟩,
  ⟨3104069,3425231⟩,
  ⟨3104024,3425192⟩,
  ⟨3103979,3425152⟩,
  ⟨3103933,3425113⟩,
  ⟨3103888,3425073⟩,
  ⟨3103842,3425034⟩,
  ⟨3103797,3424994⟩,
  ⟨3103752,3424955⟩,
  ⟨3103706,3424915⟩,
  ⟨3103661,3424876⟩,
  ⟨3103616,3424836⟩,
  ⟨3103570,3424797⟩,
  ⟨3103525,3424757⟩,
  ⟨3103480,3424718⟩,
  ⟨3103434,3424678⟩,
  ⟨3103389,3424639⟩,
  ⟨3103344,3424599⟩
]

theorem screenA111900Block13728_13760 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13728 screenA111900Boundary13760 screenA111900Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13728 screenA111900Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13760_13792 : List CellEndpoint := [
  ⟨3103299,3424560⟩,
  ⟨3103253,3424520⟩,
  ⟨3103208,3424481⟩,
  ⟨3103163,3424441⟩,
  ⟨3103117,3424402⟩,
  ⟨3103072,3424362⟩,
  ⟨3103027,3424323⟩,
  ⟨3102981,3424283⟩,
  ⟨3102936,3424244⟩,
  ⟨3102891,3424204⟩,
  ⟨3102845,3424165⟩,
  ⟨3102800,3424125⟩,
  ⟨3102755,3424086⟩,
  ⟨3102710,3424046⟩,
  ⟨3102664,3424007⟩,
  ⟨3102619,3423967⟩,
  ⟨3102574,3423928⟩,
  ⟨3102528,3423889⟩,
  ⟨3102483,3423849⟩,
  ⟨3102438,3423810⟩,
  ⟨3102393,3423770⟩,
  ⟨3102347,3423731⟩,
  ⟨3102302,3423691⟩,
  ⟨3102257,3423652⟩,
  ⟨3102212,3423612⟩,
  ⟨3102166,3423573⟩,
  ⟨3102121,3423534⟩,
  ⟨3102076,3423494⟩,
  ⟨3102031,3423455⟩,
  ⟨3101985,3423415⟩,
  ⟨3101940,3423376⟩,
  ⟨3101895,3423336⟩
]

theorem screenA111900Block13760_13792 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13760 screenA111900Boundary13792 screenA111900Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13760 screenA111900Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13792_13824 : List CellEndpoint := [
  ⟨3101850,3423297⟩,
  ⟨3101804,3423258⟩,
  ⟨3101759,3423218⟩,
  ⟨3101714,3423179⟩,
  ⟨3101669,3423139⟩,
  ⟨3101623,3423100⟩,
  ⟨3101578,3423061⟩,
  ⟨3101533,3423021⟩,
  ⟨3101488,3422982⟩,
  ⟨3101443,3422942⟩,
  ⟨3101397,3422903⟩,
  ⟨3101352,3422864⟩,
  ⟨3101307,3422824⟩,
  ⟨3101262,3422785⟩,
  ⟨3101217,3422745⟩,
  ⟨3101171,3422706⟩,
  ⟨3101126,3422667⟩,
  ⟨3101081,3422627⟩,
  ⟨3101036,3422588⟩,
  ⟨3100991,3422549⟩,
  ⟨3100945,3422509⟩,
  ⟨3100900,3422470⟩,
  ⟨3100855,3422431⟩,
  ⟨3100810,3422391⟩,
  ⟨3100765,3422352⟩,
  ⟨3100719,3422312⟩,
  ⟨3100674,3422273⟩,
  ⟨3100629,3422234⟩,
  ⟨3100584,3422194⟩,
  ⟨3100539,3422155⟩,
  ⟨3100493,3422116⟩,
  ⟨3100448,3422076⟩
]

theorem screenA111900Block13792_13824 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13792 screenA111900Boundary13824 screenA111900Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 13792 screenA111900Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows13312_13376 : List CellEndpoint := screenA111900Rows13312_13344++screenA111900Rows13344_13376
theorem screenA111900Block13312_13376 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13312 screenA111900Boundary13376 screenA111900Rows13312_13376 :=
  screenA111900Block13312_13344.append screenA111900Block13344_13376

def screenA111900Rows13376_13440 : List CellEndpoint := screenA111900Rows13376_13408++screenA111900Rows13408_13440
theorem screenA111900Block13376_13440 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13376 screenA111900Boundary13440 screenA111900Rows13376_13440 :=
  screenA111900Block13376_13408.append screenA111900Block13408_13440

def screenA111900Rows13312_13440 : List CellEndpoint := screenA111900Rows13312_13376++screenA111900Rows13376_13440
theorem screenA111900Block13312_13440 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13312 screenA111900Boundary13440 screenA111900Rows13312_13440 :=
  screenA111900Block13312_13376.append screenA111900Block13376_13440

def screenA111900Rows13440_13504 : List CellEndpoint := screenA111900Rows13440_13472++screenA111900Rows13472_13504
theorem screenA111900Block13440_13504 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13440 screenA111900Boundary13504 screenA111900Rows13440_13504 :=
  screenA111900Block13440_13472.append screenA111900Block13472_13504

def screenA111900Rows13504_13568 : List CellEndpoint := screenA111900Rows13504_13536++screenA111900Rows13536_13568
theorem screenA111900Block13504_13568 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13504 screenA111900Boundary13568 screenA111900Rows13504_13568 :=
  screenA111900Block13504_13536.append screenA111900Block13536_13568

def screenA111900Rows13440_13568 : List CellEndpoint := screenA111900Rows13440_13504++screenA111900Rows13504_13568
theorem screenA111900Block13440_13568 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13440 screenA111900Boundary13568 screenA111900Rows13440_13568 :=
  screenA111900Block13440_13504.append screenA111900Block13504_13568

def screenA111900Rows13312_13568 : List CellEndpoint := screenA111900Rows13312_13440++screenA111900Rows13440_13568
theorem screenA111900Block13312_13568 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13312 screenA111900Boundary13568 screenA111900Rows13312_13568 :=
  screenA111900Block13312_13440.append screenA111900Block13440_13568

def screenA111900Rows13568_13632 : List CellEndpoint := screenA111900Rows13568_13600++screenA111900Rows13600_13632
theorem screenA111900Block13568_13632 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13568 screenA111900Boundary13632 screenA111900Rows13568_13632 :=
  screenA111900Block13568_13600.append screenA111900Block13600_13632

def screenA111900Rows13632_13696 : List CellEndpoint := screenA111900Rows13632_13664++screenA111900Rows13664_13696
theorem screenA111900Block13632_13696 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13632 screenA111900Boundary13696 screenA111900Rows13632_13696 :=
  screenA111900Block13632_13664.append screenA111900Block13664_13696

def screenA111900Rows13568_13696 : List CellEndpoint := screenA111900Rows13568_13632++screenA111900Rows13632_13696
theorem screenA111900Block13568_13696 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13568 screenA111900Boundary13696 screenA111900Rows13568_13696 :=
  screenA111900Block13568_13632.append screenA111900Block13632_13696

def screenA111900Rows13696_13760 : List CellEndpoint := screenA111900Rows13696_13728++screenA111900Rows13728_13760
theorem screenA111900Block13696_13760 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13696 screenA111900Boundary13760 screenA111900Rows13696_13760 :=
  screenA111900Block13696_13728.append screenA111900Block13728_13760

def screenA111900Rows13760_13824 : List CellEndpoint := screenA111900Rows13760_13792++screenA111900Rows13792_13824
theorem screenA111900Block13760_13824 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13760 screenA111900Boundary13824 screenA111900Rows13760_13824 :=
  screenA111900Block13760_13792.append screenA111900Block13792_13824

def screenA111900Rows13696_13824 : List CellEndpoint := screenA111900Rows13696_13760++screenA111900Rows13760_13824
theorem screenA111900Block13696_13824 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13696 screenA111900Boundary13824 screenA111900Rows13696_13824 :=
  screenA111900Block13696_13760.append screenA111900Block13760_13824

def screenA111900Rows13568_13824 : List CellEndpoint := screenA111900Rows13568_13696++screenA111900Rows13696_13824
theorem screenA111900Block13568_13824 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13568 screenA111900Boundary13824 screenA111900Rows13568_13824 :=
  screenA111900Block13568_13696.append screenA111900Block13696_13824

def screenA111900Rows13312_13824 : List CellEndpoint := screenA111900Rows13312_13568++screenA111900Rows13568_13824
theorem screenA111900Block13312_13824 : GridCertificateBlock screenA111900Parameters screenA111900Boundary13312 screenA111900Boundary13824 screenA111900Rows13312_13824 :=
  screenA111900Block13312_13568.append screenA111900Block13568_13824

end V8.RealModel.ScreenGrid
