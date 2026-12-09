import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0549
def c28266 : Cut := ⟨28266,[(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(6632097892526662,7074237752028440),(17678029156913308,17848010206499012),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f28266 : AnnotatedLeaf := [⟨⟨2653528607955729,[0, 6, 2, 10, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24856281017700203,[7, 10, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14622956094111430,[0, 9, 2, 10, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29924828318160572,[0, 9, 6, 7, 10, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t28266 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)
def c28370 : Cut := ⟨28370,[(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-16318180760227671,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-2152720621883098,0)]⟩
def f28370 : AnnotatedLeaf := [⟨⟨9576516433344277,[2, 7, 1, 11, 8, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23407768334451763,[12, 9, 6, 2, 1, 8]⟩,(.cut 2 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26486354171882029,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12586955098249865,[9, 2, 1, 11, 5, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩]
def t28370 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def c28418 : Cut := ⟨28418,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f28418 : AnnotatedLeaf := [⟨⟨9946682923215764,[4, 9, 6, 2, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨21204683777791797,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27042215027144296,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13864012309776077,[4, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t28418 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,1) .done .done)))
def c28464 : Cut := ⟨28464,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-14792768331880861,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28464 : AnnotatedLeaf := [⟨⟨20743657654556129,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34153597751875451,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5837655698655057,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11322682932841297,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28464 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c28492 : Cut := ⟨28492,[(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f28492 : AnnotatedLeaf := [⟨⟨30835720541216519,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11317213954986703,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7792572446666291,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨22112087095058421,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t28492 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c28512 : Cut := ⟨28512,[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-392256321784566)]⟩
def f28512 : AnnotatedLeaf := [⟨⟨12308533417971378,[6, 2, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨15314651509538452,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23359278185350256,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨21075130925067848,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t28512 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c28547 : Cut := ⟨28547,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8543175010446531,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f28547 : AnnotatedLeaf := [⟨⟨9201691275903050,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21582611086713951,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27652651655612542,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13620640019698391,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t28547 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c28550 : Cut := ⟨28550,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f28550 : AnnotatedLeaf := [⟨⟨10939316910631942,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43626626143803737,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10347956882258250,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨7143694101234005,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def t28550 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c28266,c28370,c28418,c28464,c28492,c28512,c28547,c28550]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28266,t28266,c28266.box),(f28370,t28370,c28370.box),(f28418,t28418,c28418.box),(f28464,t28464,c28464.box),(f28492,t28492,c28492.box),(f28512,t28512,c28512.box),(f28547,t28547,c28547.box),(f28550,t28550,c28550.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28266 : FifthStrict.CornerKernel.rawCheck f28266 t28266 c28266.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28266 : StrictCut c28266 := physical c28266 f28266 t28266 check28266
theorem check28370 : FifthStrict.CornerKernel.rawCheck f28370 t28370 c28370.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28370 : StrictCut c28370 := physical c28370 f28370 t28370 check28370
theorem check28418 : FifthStrict.CornerKernel.rawCheck f28418 t28418 c28418.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28418 : StrictCut c28418 := physical c28418 f28418 t28418 check28418
theorem check28464 : FifthStrict.CornerKernel.rawCheck f28464 t28464 c28464.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28464 : StrictCut c28464 := physical c28464 f28464 t28464 check28464
theorem check28492 : FifthStrict.CornerKernel.rawCheck f28492 t28492 c28492.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28492 : StrictCut c28492 := physical c28492 f28492 t28492 check28492
theorem check28512 : FifthStrict.CornerKernel.rawCheck f28512 t28512 c28512.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28512 : StrictCut c28512 := physical c28512 f28512 t28512 check28512
theorem check28547 : FifthStrict.CornerKernel.rawCheck f28547 t28547 c28547.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28547 : StrictCut c28547 := physical c28547 f28547 t28547 check28547
theorem check28550 : FifthStrict.CornerKernel.rawCheck f28550 t28550 c28550.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28550 : StrictCut c28550 := physical c28550 f28550 t28550 check28550
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28266
  · exact area28370
  · exact area28418
  · exact area28464
  · exact area28492
  · exact area28512
  · exact area28547
  · exact area28550
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0549
