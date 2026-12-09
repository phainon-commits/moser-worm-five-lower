import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0030
def c33648 : Cut := ⟨33648,[(16506554754733027,18864634005409174),(431528502873734856,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,16636855469860407),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f33648 : AnnotatedLeaf := [⟨⟨24087704728542374,[4, 0, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47969889309385561,[4, 0, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t33648 : CornerProof.Search := (.branch (1,0) .done .done)
def c33681 : Cut := ⟨33681,[(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33681 : AnnotatedLeaf := [⟨⟨16585396475826942,[6, 2, 10, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨55472197562100993,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33681 : CornerProof.Search := (.branch (2,1) .done .done)
def c33717 : Cut := ⟨33717,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10660699100521802,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33717 : AnnotatedLeaf := [⟨⟨27063903642373771,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44993690395554164,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33717 : CornerProof.Search := (.branch (2,3) .done .done)
def c33798 : Cut := ⟨33798,[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33798 : AnnotatedLeaf := [⟨⟨50151204186022759,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨21906389851905176,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t33798 : CornerProof.Search := (.branch (1,3) .done .done)
def c33935 : Cut := ⟨33935,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33935 : AnnotatedLeaf := [⟨⟨15460224566856883,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨56597369471071052,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33935 : CornerProof.Search := (.branch (0,3) .done .done)
def c33946 : Cut := ⟨33946,[(72510936958291515,73100456770960552),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f33946 : AnnotatedLeaf := [⟨⟨32560803944959801,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨39496790092968134,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t33946 : CornerProof.Search := (.branch (2,3) .done .done)
def c34067 : Cut := ⟨34067,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]⟩
def f34067 : AnnotatedLeaf := [⟨⟨9918296914908433,[11, 0, 6, 2, 12, 1, 4]⟩,(.cut 3 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨62139297123019502,[11, 0, 6, 2, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t34067 : CornerProof.Search := (.branch (0,0) .done .done)
def c34068 : Cut := ⟨34068,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f34068 : AnnotatedLeaf := [⟨⟨49721052919648834,[0, 6, 2, 7, 12, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨22336541118279101,[0, 6, 2, 7, 12, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t34068 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c33648,c33681,c33717,c33798,c33935,c33946,c34067,c34068]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33648,t33648,c33648.box),(f33681,t33681,c33681.box),(f33717,t33717,c33717.box),(f33798,t33798,c33798.box),(f33935,t33935,c33935.box),(f33946,t33946,c33946.box),(f34067,t34067,c34067.box),(f34068,t34068,c34068.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33648 : FifthStrict.CornerKernel.rawCheck f33648 t33648 c33648.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33648 : StrictCut c33648 := physical c33648 f33648 t33648 check33648
theorem check33681 : FifthStrict.CornerKernel.rawCheck f33681 t33681 c33681.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33681 : StrictCut c33681 := physical c33681 f33681 t33681 check33681
theorem check33717 : FifthStrict.CornerKernel.rawCheck f33717 t33717 c33717.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33717 : StrictCut c33717 := physical c33717 f33717 t33717 check33717
theorem check33798 : FifthStrict.CornerKernel.rawCheck f33798 t33798 c33798.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33798 : StrictCut c33798 := physical c33798 f33798 t33798 check33798
theorem check33935 : FifthStrict.CornerKernel.rawCheck f33935 t33935 c33935.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33935 : StrictCut c33935 := physical c33935 f33935 t33935 check33935
theorem check33946 : FifthStrict.CornerKernel.rawCheck f33946 t33946 c33946.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33946 : StrictCut c33946 := physical c33946 f33946 t33946 check33946
theorem check34067 : FifthStrict.CornerKernel.rawCheck f34067 t34067 c34067.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34067 : StrictCut c34067 := physical c34067 f34067 t34067 check34067
theorem check34068 : FifthStrict.CornerKernel.rawCheck f34068 t34068 c34068.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34068 : StrictCut c34068 := physical c34068 f34068 t34068 check34068
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33648
  · exact area33681
  · exact area33717
  · exact area33798
  · exact area33935
  · exact area33946
  · exact area34067
  · exact area34068
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0030
