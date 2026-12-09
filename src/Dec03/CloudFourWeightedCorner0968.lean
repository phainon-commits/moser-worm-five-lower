import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0968
def c21698 : Cut := ⟨21698,[(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(0,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21698 : AnnotatedLeaf := [⟨⟨4985887301219434,[0, 9, 2, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4393916800317693,[0, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7657081983928595,[0, 9, 7, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31008766307673571,[0, 7, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16493268752179224,[0, 9, 7, 8, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨7518672892609415,[0, 9, 6, 2, 3, 1, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t21698 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done (.branch (0,3) (.branch (2,0) (.branch (1,1) (.branch (1,0) .done .done) .done) .done) .done)) .done)
def c21722 : Cut := ⟨21722,[(61310060517579817,63668139768255964),(318340698841279812,339563412097365133),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4563229448164702),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f21722 : AnnotatedLeaf := [⟨⟨7129627745445555,[0, 9, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨25769137196248828,[2, 7, 10, 1, 11, 5, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17087336201125063,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9817310574764880,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨9229868605418047,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3024313714925561,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21722 : CornerProof.Search := (.branch (2,3) (.branch (1,3) (.branch (1,2) (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done) .done) .done)
def c26138 : Cut := ⟨26138,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15069044353181680,-10806822533743494),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f26138 : AnnotatedLeaf := [⟨⟨32722053564206748,[4, 0, 9, 2, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7030980034516503,[4, 0, 5, 6, 10, 1, 11]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6643651659530596,[4, 9, 5, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12218673707096004,[5, 10, 1, 11, 12, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11838471611987666,[4, 0, 9, 5, 6, 10, 1, 7]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1603763460590416,[4, 0, 9, 5, 6, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t26138 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (0,3) .done (.branch (0,0) .done .done)) (.branch (0,3) .done (.branch (1,1) .done .done))) .done)
def c26739 : Cut := ⟨26739,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-1359848396685640),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-538180155470775,0)]⟩
def f26739 : AnnotatedLeaf := [⟨⟨5053229441250291,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7559491854747746,[2, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨16113400267617882,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14998402747925788,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24072715716103452,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4260354010282774,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t26739 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,3) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) .done .done)))) .done) .done)
def c26823 : Cut := ⟨26823,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(0,10611356628042660),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26823 : AnnotatedLeaf := [⟨⟨9988453403454405,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10031405566123175,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17641065358941840,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7606312357290980,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨9881008108919114,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16909349243198419,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t26823 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,3) (.branch (2,2) (.branch (0,1) .done .done) .done) (.branch (0,3) .done .done))) .done)
def c27242 : Cut := ⟨27242,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,0),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27242 : AnnotatedLeaf := [⟨⟨5751367438781556,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15218645126557809,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1515234219616124,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15880336609233919,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16109816915527553,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17582193728210972,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t27242 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done) (.branch (1,0) .done .done))
def c27833 : Cut := ⟨27833,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,14148475504056880),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-1343140582500049),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27833 : AnnotatedLeaf := [⟨⟨51578087345645609,[0, 2, 1, 3, 6]⟩,.terminal⟩,⟨⟨395957056095123,[0, 2, 10, 1, 3, 6]⟩,.terminal⟩,⟨⟨18537267813851253,[0, 7, 8, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1009498214558441,[0, 8, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨317363405853797,[9, 8, 1, 3, 4]⟩,.terminal⟩,⟨⟨219420201923711,[0, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t27833 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (1,2) (.branch (0,1) .done .done) .done) .done)) .done) .done)
def c28018 : Cut := ⟨28018,[(58951981266903670,60131020892241743),(328952055469322472,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2152720621883098,-1614540466412324),(-9518938776799475,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f28018 : AnnotatedLeaf := [⟨⟨28821863076388356,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3708056623478819,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1771841401563585,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12504933235993184,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4276701072384166,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20974198628119824,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t28018 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,2) (.branch (1,0) .done .done) .done)) (.branch (0,1) .done .done)))
def cuts : List Cut := [c21698,c21722,c26138,c26739,c26823,c27242,c27833,c28018]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21698,t21698,c21698.box),(f21722,t21722,c21722.box),(f26138,t26138,c26138.box),(f26739,t26739,c26739.box),(f26823,t26823,c26823.box),(f27242,t27242,c27242.box),(f27833,t27833,c27833.box),(f28018,t28018,c28018.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21698 : FifthStrict.CornerKernel.rawCheck f21698 t21698 c21698.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21698 : StrictCut c21698 := physical c21698 f21698 t21698 check21698
theorem check21722 : FifthStrict.CornerKernel.rawCheck f21722 t21722 c21722.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21722 : StrictCut c21722 := physical c21722 f21722 t21722 check21722
theorem check26138 : FifthStrict.CornerKernel.rawCheck f26138 t26138 c26138.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26138 : StrictCut c26138 := physical c26138 f26138 t26138 check26138
theorem check26739 : FifthStrict.CornerKernel.rawCheck f26739 t26739 c26739.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26739 : StrictCut c26739 := physical c26739 f26739 t26739 check26739
theorem check26823 : FifthStrict.CornerKernel.rawCheck f26823 t26823 c26823.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26823 : StrictCut c26823 := physical c26823 f26823 t26823 check26823
theorem check27242 : FifthStrict.CornerKernel.rawCheck f27242 t27242 c27242.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27242 : StrictCut c27242 := physical c27242 f27242 t27242 check27242
theorem check27833 : FifthStrict.CornerKernel.rawCheck f27833 t27833 c27833.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27833 : StrictCut c27833 := physical c27833 f27833 t27833 check27833
theorem check28018 : FifthStrict.CornerKernel.rawCheck f28018 t28018 c28018.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28018 : StrictCut c28018 := physical c28018 f28018 t28018 check28018
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21698
  · exact area21722
  · exact area26138
  · exact area26739
  · exact area26823
  · exact area27242
  · exact area27833
  · exact area28018
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0968
