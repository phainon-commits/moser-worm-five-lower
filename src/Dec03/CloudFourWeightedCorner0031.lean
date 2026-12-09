import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0031
def c34180 : Cut := ⟨34180,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f34180 : AnnotatedLeaf := [⟨⟨41673820425063837,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30383773612864098,[7, 0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩]
def t34180 : CornerProof.Search := (.branch (2,0) .done .done)
def c34243 : Cut := ⟨34243,[(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f34243 : AnnotatedLeaf := [⟨⟨50297599492546757,[2, 8, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21759994545381178,[4, 7, 9, 2, 5, 1, 11]⟩,(.rotate 6 .terminal)⟩]
def t34243 : CornerProof.Search := (.branch (1,3) .done .done)
def c34266 : Cut := ⟨34266,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,3946972727826013)]⟩
def f34266 : AnnotatedLeaf := [⟨⟨42356728762562947,[10, 0, 8, 2, 1, 3, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29700865275364988,[0, 8, 2, 12, 1, 7, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t34266 : CornerProof.Search := (.branch (0,3) .done .done)
def c34310 : Cut := ⟨34310,[(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(217532810874874538,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f34310 : AnnotatedLeaf := [⟨⟨38441243041603689,[4, 0, 2, 1, 7]⟩,.terminal⟩,⟨⟨33616350996324246,[5, 6, 12, 1, 3, 10, 11, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t34310 : CornerProof.Search := (.branch (1,0) .done .done)
def c34330 : Cut := ⟨34330,[(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(824156570080979,4305441243766194)]⟩
def f34330 : AnnotatedLeaf := [⟨⟨29251078458730916,[0, 9, 1, 3, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨42806515579197019,[0, 2, 3, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t34330 : CornerProof.Search := (.branch (2,3) .done .done)
def c34483 : Cut := ⟨34483,[(0,2358079250676146),(313919300246262037,314361440105763814),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f34483 : AnnotatedLeaf := [⟨⟨16466334776449351,[2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨55591259261478584,[4, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34483 : CornerProof.Search := (.branch (0,0) .done .done)
def c34504 : Cut := ⟨34504,[(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,14929442852796360),(5439393586742556,6799241983428195),(2152720621883097,3229080932824645)]⟩
def f34504 : AnnotatedLeaf := [⟨⟨39180235894212746,[0, 9, 2, 3, 11, 6, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨32877358143715189,[0, 8, 10, 3, 5, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t34504 : CornerProof.Search := (.branch (1,1) .done .done)
def c34537 : Cut := ⟨34537,[(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(221069929750888758,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-2072741736532579),(-5439393586742557,0),(2152720621883097,3229080932824645)]⟩
def f34537 : AnnotatedLeaf := [⟨⟨40817829674628029,[0, 2, 1, 3, 6, 10, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨31239764363299906,[0, 7, 8, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t34537 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c34180,c34243,c34266,c34310,c34330,c34483,c34504,c34537]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34180,t34180,c34180.box),(f34243,t34243,c34243.box),(f34266,t34266,c34266.box),(f34310,t34310,c34310.box),(f34330,t34330,c34330.box),(f34483,t34483,c34483.box),(f34504,t34504,c34504.box),(f34537,t34537,c34537.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34180 : FifthStrict.CornerKernel.rawCheck f34180 t34180 c34180.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34180 : StrictCut c34180 := physical c34180 f34180 t34180 check34180
theorem check34243 : FifthStrict.CornerKernel.rawCheck f34243 t34243 c34243.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34243 : StrictCut c34243 := physical c34243 f34243 t34243 check34243
theorem check34266 : FifthStrict.CornerKernel.rawCheck f34266 t34266 c34266.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34266 : StrictCut c34266 := physical c34266 f34266 t34266 check34266
theorem check34310 : FifthStrict.CornerKernel.rawCheck f34310 t34310 c34310.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34310 : StrictCut c34310 := physical c34310 f34310 t34310 check34310
theorem check34330 : FifthStrict.CornerKernel.rawCheck f34330 t34330 c34330.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34330 : StrictCut c34330 := physical c34330 f34330 t34330 check34330
theorem check34483 : FifthStrict.CornerKernel.rawCheck f34483 t34483 c34483.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34483 : StrictCut c34483 := physical c34483 f34483 t34483 check34483
theorem check34504 : FifthStrict.CornerKernel.rawCheck f34504 t34504 c34504.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34504 : StrictCut c34504 := physical c34504 f34504 t34504 check34504
theorem check34537 : FifthStrict.CornerKernel.rawCheck f34537 t34537 c34537.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34537 : StrictCut c34537 := physical c34537 f34537 t34537 check34537
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34180
  · exact area34243
  · exact area34266
  · exact area34310
  · exact area34330
  · exact area34483
  · exact area34504
  · exact area34537
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0031
