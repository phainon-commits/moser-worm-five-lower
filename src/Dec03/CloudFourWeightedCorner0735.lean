import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0735
def c10002 : Cut := ⟨10002,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f10002 : AnnotatedLeaf := [⟨⟨12090902406327049,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13719791845555332,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14093079077767008,[7, 0, 8, 3, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨28188409955347702,[7, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3965410752930843,[7, 0, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t10002 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done)
def c10170 : Cut := ⟨10170,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10170 : AnnotatedLeaf := [⟨⟨20081116447325775,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2229382984410424,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8604737127682457,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8761904972457531,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32380452506051746,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t10170 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done)
def c10206 : Cut := ⟨10206,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-3229080932824647,-2959990855089260),(-8159090380113836,-5439393586742557),(-4574531321501583,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f10206 : AnnotatedLeaf := [⟨⟨21008801621525559,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6613841721107482,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6208210501063159,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18503486906998628,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19723253287233105,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10206 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))) .done)
def c10238 : Cut := ⟨10238,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f10238 : AnnotatedLeaf := [⟨⟨5857983998928646,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22547214802556665,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14089117337157685,[2, 10, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12618631531912712,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16944646367372225,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10238 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done)
def c10624 : Cut := ⟨10624,[(0,2358079250676146),(125567720098504814,127336279536511924),(0,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f10624 : AnnotatedLeaf := [⟨⟨3981233659851615,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8381355767537357,[4, 7, 0, 2, 8, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19886685222886399,[4, 7, 0, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31052898814780330,[7, 0, 2, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8755420572872232,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10624 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done)
def c10655 : Cut := ⟨10655,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10655 : AnnotatedLeaf := [⟨⟨1913001147419975,[2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3228553759466664,[2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21201689352413957,[2, 1, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨10246670936986645,[2, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35467678841640694,[2, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t10655 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (1,1) (.branch (0,3) .done .done) .done) .done))
def c10706 : Cut := ⟨10706,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f10706 : AnnotatedLeaf := [⟨⟨14297418777960665,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12259144782729812,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7809814107329883,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11550279642533577,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26140936727373996,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t10706 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)))
def c10989 : Cut := ⟨10989,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f10989 : AnnotatedLeaf := [⟨⟨11160093679540908,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28973988979251002,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17318754640755015,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9888492308747277,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4716264429633731,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t10989 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done)
def cuts : List Cut := [c10002,c10170,c10206,c10238,c10624,c10655,c10706,c10989]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10002,t10002,c10002.box),(f10170,t10170,c10170.box),(f10206,t10206,c10206.box),(f10238,t10238,c10238.box),(f10624,t10624,c10624.box),(f10655,t10655,c10655.box),(f10706,t10706,c10706.box),(f10989,t10989,c10989.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10002 : FifthStrict.CornerKernel.rawCheck f10002 t10002 c10002.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10002 : StrictCut c10002 := physical c10002 f10002 t10002 check10002
theorem check10170 : FifthStrict.CornerKernel.rawCheck f10170 t10170 c10170.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10170 : StrictCut c10170 := physical c10170 f10170 t10170 check10170
theorem check10206 : FifthStrict.CornerKernel.rawCheck f10206 t10206 c10206.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10206 : StrictCut c10206 := physical c10206 f10206 t10206 check10206
theorem check10238 : FifthStrict.CornerKernel.rawCheck f10238 t10238 c10238.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10238 : StrictCut c10238 := physical c10238 f10238 t10238 check10238
theorem check10624 : FifthStrict.CornerKernel.rawCheck f10624 t10624 c10624.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10624 : StrictCut c10624 := physical c10624 f10624 t10624 check10624
theorem check10655 : FifthStrict.CornerKernel.rawCheck f10655 t10655 c10655.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10655 : StrictCut c10655 := physical c10655 f10655 t10655 check10655
theorem check10706 : FifthStrict.CornerKernel.rawCheck f10706 t10706 c10706.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10706 : StrictCut c10706 := physical c10706 f10706 t10706 check10706
theorem check10989 : FifthStrict.CornerKernel.rawCheck f10989 t10989 c10989.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10989 : StrictCut c10989 := physical c10989 f10989 t10989 check10989
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10002
  · exact area10170
  · exact area10206
  · exact area10238
  · exact area10624
  · exact area10655
  · exact area10706
  · exact area10989
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0735
