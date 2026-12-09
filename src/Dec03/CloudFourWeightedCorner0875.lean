import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0875
def c27193 : Cut := ⟨27193,[(66026219018932111,75458536021636699),(367860363105478894,371397481981493114),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27193 : AnnotatedLeaf := [⟨⟨14144423572283546,[0, 9, 2, 7, 1, 8]⟩,(.rotate 5 .terminal)⟩,⟨⟨3893752430021479,[0, 9, 6, 7, 1, 11, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13595650518143632,[0, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26590869532693589,[0, 6, 7, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13832897984785688,[0, 6, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t27193 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)))
def c27357 : Cut := ⟨27357,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f27357 : AnnotatedLeaf := [⟨⟨8592939570156191,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16983757661093590,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13286915937435645,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26044412337568460,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7149568531674047,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t27357 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (1,0) (.branch (2,3) (.branch (0,0) .done .done) .done) .done) .done))
def c27368 : Cut := ⟨27368,[(11790396253380733,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(2719696793371278,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]⟩
def f27368 : AnnotatedLeaf := [⟨⟨11330812675450755,[0, 9, 2, 3, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2994683055796412,[0, 9, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨7496459842210531,[0, 9, 2, 10, 3, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24846328375610372,[0, 9, 6, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25389310088859863,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27368 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (2,0) .done (.branch (2,1) (.branch (0,0) .done .done) .done)) .done))
def c27396 : Cut := ⟨27396,[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,10611356628042660),(679924198342819,1359848396685639),(-8306029865588008,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f27396 : AnnotatedLeaf := [⟨⟨21392424074450095,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18671163991576164,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨10270675555346094,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5037857687997785,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16685472728557796,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27396 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done))) .done)
def c27428 : Cut := ⟨27428,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,10611356628042660),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27428 : AnnotatedLeaf := [⟨⟨3363443990238596,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨43224664068016858,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15251561699251326,[2, 7, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨8474930055766742,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1742994224654411,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27428 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done))) .done)
def c27473 : Cut := ⟨27473,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27473 : AnnotatedLeaf := [⟨⟨8339934260619545,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36900115788745929,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18989564450005992,[0, 9, 6, 2, 7, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3497484589919227,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4330494948637241,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t27473 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (2,2) (.branch (1,3) .done .done) .done)) .done) .done)
def c27555 : Cut := ⟨27555,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-7534522176590841),(0,4079545190056917),(-2152720621883098,0)]⟩
def f27555 : AnnotatedLeaf := [⟨⟨16325505558776813,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20917849085179006,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18782649267286231,[0, 9, 5, 10, 1, 11, 3, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14350410148788940,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1681179977896944,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27555 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (0,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))
def c27618 : Cut := ⟨27618,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f27618 : AnnotatedLeaf := [⟨⟨10977634617087203,[0, 2, 5, 12, 1, 3, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18669882356538723,[0, 8, 5, 1, 3, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14670518213411760,[11, 5, 1, 3, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6694569926683830,[0, 8, 2, 5, 12, 1, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21044988924206418,[0, 2, 5, 1, 7]⟩,.terminal⟩]
def t27618 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (2,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done)) .done))
def cuts : List Cut := [c27193,c27357,c27368,c27396,c27428,c27473,c27555,c27618]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27193,t27193,c27193.box),(f27357,t27357,c27357.box),(f27368,t27368,c27368.box),(f27396,t27396,c27396.box),(f27428,t27428,c27428.box),(f27473,t27473,c27473.box),(f27555,t27555,c27555.box),(f27618,t27618,c27618.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27193 : FifthStrict.CornerKernel.rawCheck f27193 t27193 c27193.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27193 : StrictCut c27193 := physical c27193 f27193 t27193 check27193
theorem check27357 : FifthStrict.CornerKernel.rawCheck f27357 t27357 c27357.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27357 : StrictCut c27357 := physical c27357 f27357 t27357 check27357
theorem check27368 : FifthStrict.CornerKernel.rawCheck f27368 t27368 c27368.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27368 : StrictCut c27368 := physical c27368 f27368 t27368 check27368
theorem check27396 : FifthStrict.CornerKernel.rawCheck f27396 t27396 c27396.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27396 : StrictCut c27396 := physical c27396 f27396 t27396 check27396
theorem check27428 : FifthStrict.CornerKernel.rawCheck f27428 t27428 c27428.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27428 : StrictCut c27428 := physical c27428 f27428 t27428 check27428
theorem check27473 : FifthStrict.CornerKernel.rawCheck f27473 t27473 c27473.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27473 : StrictCut c27473 := physical c27473 f27473 t27473 check27473
theorem check27555 : FifthStrict.CornerKernel.rawCheck f27555 t27555 c27555.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27555 : StrictCut c27555 := physical c27555 f27555 t27555 check27555
theorem check27618 : FifthStrict.CornerKernel.rawCheck f27618 t27618 c27618.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27618 : StrictCut c27618 := physical c27618 f27618 t27618 check27618
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27193
  · exact area27357
  · exact area27368
  · exact area27396
  · exact area27428
  · exact area27473
  · exact area27555
  · exact area27618
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0875
