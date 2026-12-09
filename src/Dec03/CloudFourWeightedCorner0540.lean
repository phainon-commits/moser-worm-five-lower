import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0540
def c20947 : Cut := ⟨20947,[(0,1179039625338073),(424454265121706416,438602740625763297),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]⟩
def f20947 : AnnotatedLeaf := [⟨⟨3854729780230697,[0, 2, 6, 12, 1, 8, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17033753148358390,[8, 11, 0, 2, 6, 1, 9]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨33732710286019923,[0, 2, 6, 12, 1, 8]⟩,(.rotate 5 .terminal)⟩,⟨⟨17436400823318924,[0, 6, 12, 9, 4, 10, 11]⟩,(.rotate 3 .terminal)⟩]
def t20947 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,1) .done .done)))
def c20953 : Cut := ⟨20953,[(4716158501352293,9432317002704587),(424454265121706416,452751216129820178),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f20953 : AnnotatedLeaf := [⟨⟨60909031591045728,[0, 2, 6, 12, 1, 9, 7, 4, 10]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1113690107820867,[0, 2, 6, 12, 1, 4, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4011764322311531,[8, 0, 2, 12, 1, 9]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6023108016749808,[8, 0, 12, 1, 9, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t20953 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)
def c20966 : Cut := ⟨20966,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f20966 : AnnotatedLeaf := [⟨⟨15844510742280102,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11814652830163241,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12207522650303446,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32190907815181144,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t20966 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def c20984 : Cut := ⟨20984,[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f20984 : AnnotatedLeaf := [⟨⟨28223900338024014,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨5013889170492949,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨14504818187712361,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨24314986341698609,[0, 9, 2, 7, 10, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t20984 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done .done)) .done)
def c20994 : Cut := ⟨20994,[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20994 : AnnotatedLeaf := [⟨⟨20240234170595515,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨14255356382420124,[0, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22273952396500915,[4, 0, 5, 10, 1]⟩,.terminal⟩,⟨⟨15288051088411381,[4, 0, 5, 1, 11]⟩,.terminal⟩]
def t20994 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)
def c21023 : Cut := ⟨21023,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-9751392792142142),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f21023 : AnnotatedLeaf := [⟨⟨32875589345954340,[0, 2, 1, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5847215501760820,[0, 5, 6, 10, 1, 11, 12, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15505337736813803,[0, 5, 10, 1, 11, 7, 12, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17829451453398972,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 3 true (.side 0 true) .terminal .terminal))⟩]
def t21023 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)
def c21047 : Cut := ⟨21047,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f21047 : AnnotatedLeaf := [⟨⟨35686936517099772,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨995535830720531,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨6636370174231840,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28738751515875791,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21047 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c21083 : Cut := ⟨21083,[(62489100142917890,63668139768255964),(84890853024341283,90196531338362613),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f21083 : AnnotatedLeaf := [⟨⟨20916390804507257,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25794096675580,[5, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29884854932080873,[2, 10, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21230554204664224,[5, 10, 1, 3, 4, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t21083 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c20947,c20953,c20966,c20984,c20994,c21023,c21047,c21083]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20947,t20947,c20947.box),(f20953,t20953,c20953.box),(f20966,t20966,c20966.box),(f20984,t20984,c20984.box),(f20994,t20994,c20994.box),(f21023,t21023,c21023.box),(f21047,t21047,c21047.box),(f21083,t21083,c21083.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20947 : FifthStrict.CornerKernel.rawCheck f20947 t20947 c20947.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20947 : StrictCut c20947 := physical c20947 f20947 t20947 check20947
theorem check20953 : FifthStrict.CornerKernel.rawCheck f20953 t20953 c20953.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20953 : StrictCut c20953 := physical c20953 f20953 t20953 check20953
theorem check20966 : FifthStrict.CornerKernel.rawCheck f20966 t20966 c20966.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20966 : StrictCut c20966 := physical c20966 f20966 t20966 check20966
theorem check20984 : FifthStrict.CornerKernel.rawCheck f20984 t20984 c20984.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20984 : StrictCut c20984 := physical c20984 f20984 t20984 check20984
theorem check20994 : FifthStrict.CornerKernel.rawCheck f20994 t20994 c20994.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20994 : StrictCut c20994 := physical c20994 f20994 t20994 check20994
theorem check21023 : FifthStrict.CornerKernel.rawCheck f21023 t21023 c21023.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21023 : StrictCut c21023 := physical c21023 f21023 t21023 check21023
theorem check21047 : FifthStrict.CornerKernel.rawCheck f21047 t21047 c21047.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21047 : StrictCut c21047 := physical c21047 f21047 t21047 check21047
theorem check21083 : FifthStrict.CornerKernel.rawCheck f21083 t21083 c21083.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21083 : StrictCut c21083 := physical c21083 f21083 t21083 check21083
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20947
  · exact area20953
  · exact area20966
  · exact area20984
  · exact area20994
  · exact area21023
  · exact area21047
  · exact area21083
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0540
