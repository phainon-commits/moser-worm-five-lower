import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0276
def c17056 : Cut := ⟨17056,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f17056 : AnnotatedLeaf := [⟨⟨16103378673771054,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22012324048755667,[0, 8, 5, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33941891315401214,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17056 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c17306 : Cut := ⟨17306,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]⟩
def f17306 : AnnotatedLeaf := [⟨⟨29599406957980486,[0, 9, 8, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24684788076029076,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17773399003918372,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t17306 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c17325 : Cut := ⟨17325,[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,21757574346970226),(-11738823381365399,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f17325 : AnnotatedLeaf := [⟨⟨42848896656267293,[0, 9, 7, 8, 10, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨21358604512565344,[0, 7, 8, 10, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7850092869095297,[0, 9, 8, 10, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t17325 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c17342 : Cut := ⟨17342,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17342 : AnnotatedLeaf := [⟨⟨4451398079830471,[0, 9, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4456264705616604,[0, 7, 8, 10, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨63149931252480859,[0, 9, 7, 8, 1, 11, 6]⟩,(.rotate 6 .terminal)⟩]
def t17342 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c17359 : Cut := ⟨17359,[(0,4716158501352293),(113187804032455044,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]⟩
def f17359 : AnnotatedLeaf := [⟨⟨21077000099057192,[12, 0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨28745561218004000,[0, 9, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22235032720866743,[12, 0, 9, 2, 3, 11, 4]⟩,.terminal⟩]
def t17359 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c17530 : Cut := ⟨17530,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f17530 : AnnotatedLeaf := [⟨⟨7077438447696517,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15232485460036101,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49747670130195317,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17530 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c17566 : Cut := ⟨17566,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f17566 : AnnotatedLeaf := [⟨⟨41002496900018294,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨28470062366324942,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨2585034771584698,[0, 9, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17566 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c17590 : Cut := ⟨17590,[(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17590 : AnnotatedLeaf := [⟨⟨23265749662074441,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8745576217245379,[6, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40046268158608115,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17590 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c17056,c17306,c17325,c17342,c17359,c17530,c17566,c17590]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17056,t17056,c17056.box),(f17306,t17306,c17306.box),(f17325,t17325,c17325.box),(f17342,t17342,c17342.box),(f17359,t17359,c17359.box),(f17530,t17530,c17530.box),(f17566,t17566,c17566.box),(f17590,t17590,c17590.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17056 : FifthStrict.CornerKernel.rawCheck f17056 t17056 c17056.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17056 : StrictCut c17056 := physical c17056 f17056 t17056 check17056
theorem check17306 : FifthStrict.CornerKernel.rawCheck f17306 t17306 c17306.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17306 : StrictCut c17306 := physical c17306 f17306 t17306 check17306
theorem check17325 : FifthStrict.CornerKernel.rawCheck f17325 t17325 c17325.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17325 : StrictCut c17325 := physical c17325 f17325 t17325 check17325
theorem check17342 : FifthStrict.CornerKernel.rawCheck f17342 t17342 c17342.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17342 : StrictCut c17342 := physical c17342 f17342 t17342 check17342
theorem check17359 : FifthStrict.CornerKernel.rawCheck f17359 t17359 c17359.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17359 : StrictCut c17359 := physical c17359 f17359 t17359 check17359
theorem check17530 : FifthStrict.CornerKernel.rawCheck f17530 t17530 c17530.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17530 : StrictCut c17530 := physical c17530 f17530 t17530 check17530
theorem check17566 : FifthStrict.CornerKernel.rawCheck f17566 t17566 c17566.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17566 : StrictCut c17566 := physical c17566 f17566 t17566 check17566
theorem check17590 : FifthStrict.CornerKernel.rawCheck f17590 t17590 c17590.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17590 : StrictCut c17590 := physical c17590 f17590 t17590 check17590
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17056
  · exact area17306
  · exact area17325
  · exact area17342
  · exact area17359
  · exact area17530
  · exact area17566
  · exact area17590
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0276
