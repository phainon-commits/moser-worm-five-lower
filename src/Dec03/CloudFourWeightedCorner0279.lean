import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0279
def c18890 : Cut := ⟨18890,[(56593902016227524,58951981266903670),(7074237752028440,28296951008113761),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f18890 : AnnotatedLeaf := [⟨⟨870040467193688,[9, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35702181094420506,[2, 1, 4, 9, 5]⟩,.terminal⟩,⟨⟨35485372476313740,[9, 2, 6, 1, 7, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t18890 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c19050 : Cut := ⟨19050,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f19050 : AnnotatedLeaf := [⟨⟨6210006464536961,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨49862893609768883,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15984693963622091,[7, 0, 2, 3, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t19050 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c19081 : Cut := ⟨19081,[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19081 : AnnotatedLeaf := [⟨⟨18776052898955217,[4, 7, 12, 0, 2, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨34451757342101615,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18829783796871102,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19081 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done .done))
def c19135 : Cut := ⟨19135,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(1076360310941548,2152720621883097),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19135 : AnnotatedLeaf := [⟨⟨8623817978583701,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨34796156540748298,[0, 2, 5, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28637619518595936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t19135 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c19212 : Cut := ⟨19212,[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19212 : AnnotatedLeaf := [⟨⟨26293911783218697,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1469448395003543,[0, 2, 10, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨44294233859705694,[0, 9, 8, 10, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t19212 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def c19216 : Cut := ⟨19216,[(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19216 : AnnotatedLeaf := [⟨⟨114553271776866,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2942647165722434,[0, 9, 7, 8, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨69000393600428635,[8, 10, 1, 6, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩]
def t19216 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c19280 : Cut := ⟨19280,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]⟩
def f19280 : AnnotatedLeaf := [⟨⟨34969022420614911,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨6939632190209057,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30148939427103966,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19280 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c19354 : Cut := ⟨19354,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19354 : AnnotatedLeaf := [⟨⟨19077196644476872,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18543564764341771,[4, 12, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34436832629109292,[5, 12, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t19354 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
def cuts : List Cut := [c18890,c19050,c19081,c19135,c19212,c19216,c19280,c19354]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18890,t18890,c18890.box),(f19050,t19050,c19050.box),(f19081,t19081,c19081.box),(f19135,t19135,c19135.box),(f19212,t19212,c19212.box),(f19216,t19216,c19216.box),(f19280,t19280,c19280.box),(f19354,t19354,c19354.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18890 : FifthStrict.CornerKernel.rawCheck f18890 t18890 c18890.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18890 : StrictCut c18890 := physical c18890 f18890 t18890 check18890
theorem check19050 : FifthStrict.CornerKernel.rawCheck f19050 t19050 c19050.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19050 : StrictCut c19050 := physical c19050 f19050 t19050 check19050
theorem check19081 : FifthStrict.CornerKernel.rawCheck f19081 t19081 c19081.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19081 : StrictCut c19081 := physical c19081 f19081 t19081 check19081
theorem check19135 : FifthStrict.CornerKernel.rawCheck f19135 t19135 c19135.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19135 : StrictCut c19135 := physical c19135 f19135 t19135 check19135
theorem check19212 : FifthStrict.CornerKernel.rawCheck f19212 t19212 c19212.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19212 : StrictCut c19212 := physical c19212 f19212 t19212 check19212
theorem check19216 : FifthStrict.CornerKernel.rawCheck f19216 t19216 c19216.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19216 : StrictCut c19216 := physical c19216 f19216 t19216 check19216
theorem check19280 : FifthStrict.CornerKernel.rawCheck f19280 t19280 c19280.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19280 : StrictCut c19280 := physical c19280 f19280 t19280 check19280
theorem check19354 : FifthStrict.CornerKernel.rawCheck f19354 t19354 c19354.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19354 : StrictCut c19354 := physical c19354 f19354 t19354 check19354
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18890
  · exact area19050
  · exact area19081
  · exact area19135
  · exact area19212
  · exact area19216
  · exact area19280
  · exact area19354
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0279
