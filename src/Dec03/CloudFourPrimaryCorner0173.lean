import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0173
def c326 : Cut := ⟨326,[(60131020892241743,60720540704910780),(81353734148327062,84890853024341283),(0,7074237752028440),(8499052479285243,8839014578456653),(-4305441243766195,-4036351166030808),(-4470940964024686,-2719696793371279),(-7511410423879115,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f326 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t326 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (2,3) .done (.branch (2,1) .done .done)))))
def c385 : Cut := ⟨385,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f385 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 3, 1, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t385 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done (.branch (1,1) .done (.branch (0,3) .done .done)))) .done)
def c489 : Cut := ⟨489,[(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16658142859399081,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f489 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 8, 2, 5, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t489 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (0,0) (.branch (2,3) .done .done) .done))))
def c510 : Cut := ⟨510,[(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-269090077735388,0),(-10878787173485114,-10198862975142295),(0,3020224878809474),(-5439393586742557,-2719696793371279),(0,3326055322304949)]⟩
def f510 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t510 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,3) (.branch (0,3) .done (.branch (1,1) .done .done)) .done) .done) .done)
def c543 : Cut := ⟨543,[(0,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10905465777101716),(-21757574346970227,-19037877553598949),(9413500322179490,12916323731298582),(-11558711371827934,-10878787173485114),(4305441243766194,5381801554707742)]⟩
def f543 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t543 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (2,1) (.branch (1,0) .done .done) .done)) .done))
def c555 : Cut := ⟨555,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9110295657410758),(-14278408165199213,-13598483966856393),(9956332876209323,10225422953944710),(-5439393586742557,-4079545190056918),(1330700559465342,2152720621883097)]⟩
def f555 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t555 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done))
def c559 : Cut := ⟨559,[(0,4716158501352293),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10225422953944710,10494513031680097),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f559 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t559 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (1,3) .done .done)))) .done)
def c560 : Cut := ⟨560,[(0,4716158501352293),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10225422953944710,10494513031680097),(-14958332363542032,-13598483966856393),(10814987379723931,11839963420357033),(-5439393586742557,-2719696793371279),(2754591764148055,4305441243766194)]⟩
def f560 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t560 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) .done .done)))) .done)
def cuts : List Cut := [c326,c385,c489,c510,c543,c555,c559,c560]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f326,t326,c326.box),(f385,t385,c385.box),(f489,t489,c489.box),(f510,t510,c510.box),(f543,t543,c543.box),(f555,t555,c555.box),(f559,t559,c559.box),(f560,t560,c560.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check326 : FifthStrict.CornerKernel.rawCheck f326 t326 c326.box = true := check_of_batch batchCheckOK 0 rfl
theorem area326 : StrictCut c326 := physical c326 f326 t326 check326
theorem check385 : FifthStrict.CornerKernel.rawCheck f385 t385 c385.box = true := check_of_batch batchCheckOK 1 rfl
theorem area385 : StrictCut c385 := physical c385 f385 t385 check385
theorem check489 : FifthStrict.CornerKernel.rawCheck f489 t489 c489.box = true := check_of_batch batchCheckOK 2 rfl
theorem area489 : StrictCut c489 := physical c489 f489 t489 check489
theorem check510 : FifthStrict.CornerKernel.rawCheck f510 t510 c510.box = true := check_of_batch batchCheckOK 3 rfl
theorem area510 : StrictCut c510 := physical c510 f510 t510 check510
theorem check543 : FifthStrict.CornerKernel.rawCheck f543 t543 c543.box = true := check_of_batch batchCheckOK 4 rfl
theorem area543 : StrictCut c543 := physical c543 f543 t543 check543
theorem check555 : FifthStrict.CornerKernel.rawCheck f555 t555 c555.box = true := check_of_batch batchCheckOK 5 rfl
theorem area555 : StrictCut c555 := physical c555 f555 t555 check555
theorem check559 : FifthStrict.CornerKernel.rawCheck f559 t559 c559.box = true := check_of_batch batchCheckOK 6 rfl
theorem area559 : StrictCut c559 := physical c559 f559 t559 check559
theorem check560 : FifthStrict.CornerKernel.rawCheck f560 t560 c560.box = true := check_of_batch batchCheckOK 7 rfl
theorem area560 : StrictCut c560 := physical c560 f560 t560 check560
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area326
  · exact area385
  · exact area489
  · exact area510
  · exact area543
  · exact area555
  · exact area559
  · exact area560
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0173
