import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0081
def c33510 : Cut := ⟨33510,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f33510 : AnnotatedLeaf := [⟨⟨22111379439539461,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15763584659855956,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34182629938532517,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t33510 : CornerProof.Search := (.branch (2,0) .done .done)
def c33574 : Cut := ⟨33574,[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]⟩
def f33574 : AnnotatedLeaf := [⟨⟨36317804248037002,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17286002158421768,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18453787631469165,[0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33574 : CornerProof.Search := (.branch (1,0) .done .done)
def c33628 : Cut := ⟨33628,[(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f33628 : AnnotatedLeaf := [⟨⟨2556630962466605,[8, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11790387363313375,[8, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨57710575712147955,[8, 0, 2, 6, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t33628 : CornerProof.Search := (.branch (1,0) .done .done)
def c33729 : Cut := ⟨33729,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33729 : AnnotatedLeaf := [⟨⟨2738336795912197,[0, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45199095539333266,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24120161702682472,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33729 : CornerProof.Search := (.branch (2,3) .done .done)
def c33800 : Cut := ⟨33800,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f33800 : AnnotatedLeaf := [⟨⟨11569317258878397,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨15617471602927805,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨44870805176121732,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t33800 : CornerProof.Search := (.branch (1,0) .done .done)
def c33857 : Cut := ⟨33857,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-11301783264886261,-10763603109415486),(679924198342819,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33857 : AnnotatedLeaf := [⟨⟨19454453529544097,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26227446336587359,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26375694171796478,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33857 : CornerProof.Search := (.branch (2,0) .done .done)
def c33869 : Cut := ⟨33869,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33869 : AnnotatedLeaf := [⟨⟨4808385884270768,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51097282277273507,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16151925876383660,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33869 : CornerProof.Search := (.branch (2,3) .done .done)
def c33922 : Cut := ⟨33922,[(68384298269608258,69563337894946331),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(13786908450370079,16318180760227669),(-12378143575827809,-11839963420357035),(12238635570170752,12918559768513571),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33922 : AnnotatedLeaf := [⟨⟨12617207326185184,[2, 7, 10, 3, 1, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31181593564669780,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28258793147072971,[0, 9, 2, 7, 3, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33922 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c33510,c33574,c33628,c33729,c33800,c33857,c33869,c33922]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33510,t33510,c33510.box),(f33574,t33574,c33574.box),(f33628,t33628,c33628.box),(f33729,t33729,c33729.box),(f33800,t33800,c33800.box),(f33857,t33857,c33857.box),(f33869,t33869,c33869.box),(f33922,t33922,c33922.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33510 : FifthStrict.CornerKernel.rawCheck f33510 t33510 c33510.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33510 : StrictCut c33510 := physical c33510 f33510 t33510 check33510
theorem check33574 : FifthStrict.CornerKernel.rawCheck f33574 t33574 c33574.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33574 : StrictCut c33574 := physical c33574 f33574 t33574 check33574
theorem check33628 : FifthStrict.CornerKernel.rawCheck f33628 t33628 c33628.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33628 : StrictCut c33628 := physical c33628 f33628 t33628 check33628
theorem check33729 : FifthStrict.CornerKernel.rawCheck f33729 t33729 c33729.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33729 : StrictCut c33729 := physical c33729 f33729 t33729 check33729
theorem check33800 : FifthStrict.CornerKernel.rawCheck f33800 t33800 c33800.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33800 : StrictCut c33800 := physical c33800 f33800 t33800 check33800
theorem check33857 : FifthStrict.CornerKernel.rawCheck f33857 t33857 c33857.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33857 : StrictCut c33857 := physical c33857 f33857 t33857 check33857
theorem check33869 : FifthStrict.CornerKernel.rawCheck f33869 t33869 c33869.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33869 : StrictCut c33869 := physical c33869 f33869 t33869 check33869
theorem check33922 : FifthStrict.CornerKernel.rawCheck f33922 t33922 c33922.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33922 : StrictCut c33922 := physical c33922 f33922 t33922 check33922
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33510
  · exact area33574
  · exact area33628
  · exact area33729
  · exact area33800
  · exact area33857
  · exact area33869
  · exact area33922
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0081
