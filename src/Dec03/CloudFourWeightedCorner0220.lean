import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0220
def c20698 : Cut := ⟨20698,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-679924198342820),(-3229080932824647,-1076360310941549)]⟩
def f20698 : AnnotatedLeaf := [⟨⟨4856773428215138,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6280821936049685,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16215453813057990,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5943474509390989,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18670225243911263,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12102944827660800,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7987900279642068,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20698 : CornerProof.Search := (.branch (0,1) .done .done)
theorem check20698 : FifthStrict.CornerKernel.rawCheck f20698 t20698 c20698.box = true := by decide +kernel
theorem area20698 : StrictCut c20698 := physical c20698 f20698 t20698 check20698
def c21437 : Cut := ⟨21437,[(4716158501352293,7074237752028440),(120262041784483484,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(3229080932824645,4305441243766194),(2719696793371278,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f21437 : AnnotatedLeaf := [⟨⟨1454503433812349,[0, 2, 3, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨728572748778993,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1160881347893128,[0, 2, 3, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1219073331514093,[0, 9, 8, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨27998154588425258,[0, 2, 5, 3, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18119287290865136,[0, 8, 3, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨21377121296638976,[4, 0, 8, 3, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t21437 : CornerProof.Search := (.branch (0,1) .done .done)
theorem check21437 : FifthStrict.CornerKernel.rawCheck f21437 t21437 c21437.box = true := by decide +kernel
theorem area21437 : StrictCut c21437 := physical c21437 f21437 t21437 check21437
def c21609 : Cut := ⟨21609,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f21609 : AnnotatedLeaf := [⟨⟨5068374727591194,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨56524138491171,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17155516015739840,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6201123924919905,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8384617462912840,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21372676546688813,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13818761221584169,[2, 7, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t21609 : CornerProof.Search := (.branch (1,3) .done .done)
theorem check21609 : FifthStrict.CornerKernel.rawCheck f21609 t21609 c21609.box = true := by decide +kernel
theorem area21609 : StrictCut c21609 := physical c21609 f21609 t21609 check21609
def c25511 : Cut := ⟨25511,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-16318180760227671,-14361341137461124),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25511 : AnnotatedLeaf := [⟨⟨9294990809440003,[4, 0, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨6783077778515106,[2, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21709931328654160,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨13083190685429540,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13278052866647,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16628988382487521,[4, 0, 6, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩,⟨⟨4544137000534956,[0, 9, 6, 2, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t25511 : CornerProof.Search := (.branch (1,0) .done .done)
theorem check25511 : FifthStrict.CornerKernel.rawCheck f25511 t25511 c25511.box = true := by decide +kernel
theorem area25511 : StrictCut c25511 := physical c25511 f25511 t25511 check25511
def c26626 : Cut := ⟨26626,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f26626 : AnnotatedLeaf := [⟨⟨18590321837658750,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1885171349795851,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5138411893611481,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1516004299122837,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19090431803971356,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16052711272309601,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9784541581458057,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26626 : CornerProof.Search := (.branch (2,0) .done .done)
theorem check26626 : FifthStrict.CornerKernel.rawCheck f26626 t26626 c26626.box = true := by decide +kernel
theorem area26626 : StrictCut c26626 := physical c26626 f26626 t26626 check26626
def c26639 : Cut := ⟨26639,[(60131020892241743,61310060517579817),(333373454064340247,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f26639 : AnnotatedLeaf := [⟨⟨6655478983498679,[2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨313231551349936,[2, 7, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4151718188483415,[2, 7, 10, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4949373345369186,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20264159473808088,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23966274015611872,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11757358479806756,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26639 : CornerProof.Search := (.branch (0,0) .done .done)
theorem check26639 : FifthStrict.CornerKernel.rawCheck f26639 t26639 c26639.box = true := by decide +kernel
theorem area26639 : StrictCut c26639 := physical c26639 f26639 t26639 check26639
def c26659 : Cut := ⟨26659,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-10878787173485114,-6799241983428197),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,1076360310941548)]⟩
def f26659 : AnnotatedLeaf := [⟨⟨8114662261703433,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3921574155309899,[2, 7, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3465275205672243,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7541990297694524,[2, 7, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21536063322117330,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18500961864788351,[2, 7, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8977066930642151,[2, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t26659 : CornerProof.Search := (.branch (1,3) .done .done)
theorem check26659 : FifthStrict.CornerKernel.rawCheck f26659 t26659 c26659.box = true := by decide +kernel
theorem area26659 : StrictCut c26659 := physical c26659 f26659 t26659 check26659
def c27230 : Cut := ⟨27230,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f27230 : AnnotatedLeaf := [⟨⟨514915568602094,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1279392814321763,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11669437827029584,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20085628333576459,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14046915452204204,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9272735596053616,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15188568446140211,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27230 : CornerProof.Search := (.branch (1,3) .done .done)
theorem check27230 : FifthStrict.CornerKernel.rawCheck f27230 t27230 c27230.box = true := by decide +kernel
theorem area27230 : StrictCut c27230 := physical c27230 f27230 t27230 check27230
def cuts : List Cut := [c20698,c21437,c21609,c25511,c26626,c26639,c26659,c27230]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20698
  · exact area21437
  · exact area21609
  · exact area25511
  · exact area26626
  · exact area26639
  · exact area26659
  · exact area27230
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0220
