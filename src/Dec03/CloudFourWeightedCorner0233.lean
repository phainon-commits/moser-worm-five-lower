import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0233
def c9392 : Cut := ⟨9392,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f9392 : AnnotatedLeaf := [⟨⟨20103073621208230,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨51954520416719705,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9392 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c9415 : Cut := ⟨9415,[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8782001979549898,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9415 : AnnotatedLeaf := [⟨⟨29790284570225602,[8, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨42267309467702333,[9, 2, 6, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t9415 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c9491 : Cut := ⟨9491,[(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f9491 : AnnotatedLeaf := [⟨⟨1332636674959547,[4, 7, 9, 0, 8, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨70724957362968388,[4, 7, 0, 8, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩]
def t9491 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c9593 : Cut := ⟨9593,[(61310060517579817,61899580330248853),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-6119317785085377,-5779355685913967),(-1614540466412324,-1345450388676937),(-10878787173485114,-9518938776799475),(-3704991077255664,-2341162759507324),(-2719696793371279,-1359848396685640),(-2002626094653974,0)]⟩
def f9593 : AnnotatedLeaf := [⟨⟨12647045439127568,[5, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨59410548598800367,[4, 0, 9, 6, 2, 10, 1, 3]⟩,.terminal⟩]
def t9593 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c9685 : Cut := ⟨9685,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f9685 : AnnotatedLeaf := [⟨⟨11085719577969849,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨60971874459958086,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t9685 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c9748 : Cut := ⟨9748,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f9748 : AnnotatedLeaf := [⟨⟨29763132620273764,[4, 6, 2, 7, 10, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨42294461417654171,[4, 6, 2, 10, 1, 11, 5]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t9748 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c9882 : Cut := ⟨9882,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9882 : AnnotatedLeaf := [⟨⟨22769647322469333,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨49287946715458602,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t9882 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c9978 : Cut := ⟨9978,[(0,589519812669036),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(717966014323225,2152720621883097)]⟩
def f9978 : AnnotatedLeaf := [⟨⟨19918831216337315,[7, 0, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨52138762821590620,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9978 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c9392,c9415,c9491,c9593,c9685,c9748,c9882,c9978]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9392,t9392,c9392.box),(f9415,t9415,c9415.box),(f9491,t9491,c9491.box),(f9593,t9593,c9593.box),(f9685,t9685,c9685.box),(f9748,t9748,c9748.box),(f9882,t9882,c9882.box),(f9978,t9978,c9978.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9392 : FifthStrict.CornerKernel.rawCheck f9392 t9392 c9392.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9392 : StrictCut c9392 := physical c9392 f9392 t9392 check9392
theorem check9415 : FifthStrict.CornerKernel.rawCheck f9415 t9415 c9415.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9415 : StrictCut c9415 := physical c9415 f9415 t9415 check9415
theorem check9491 : FifthStrict.CornerKernel.rawCheck f9491 t9491 c9491.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9491 : StrictCut c9491 := physical c9491 f9491 t9491 check9491
theorem check9593 : FifthStrict.CornerKernel.rawCheck f9593 t9593 c9593.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9593 : StrictCut c9593 := physical c9593 f9593 t9593 check9593
theorem check9685 : FifthStrict.CornerKernel.rawCheck f9685 t9685 c9685.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9685 : StrictCut c9685 := physical c9685 f9685 t9685 check9685
theorem check9748 : FifthStrict.CornerKernel.rawCheck f9748 t9748 c9748.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9748 : StrictCut c9748 := physical c9748 f9748 t9748 check9748
theorem check9882 : FifthStrict.CornerKernel.rawCheck f9882 t9882 c9882.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9882 : StrictCut c9882 := physical c9882 f9882 t9882 check9882
theorem check9978 : FifthStrict.CornerKernel.rawCheck f9978 t9978 c9978.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9978 : StrictCut c9978 := physical c9978 f9978 t9978 check9978
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9392
  · exact area9415
  · exact area9491
  · exact area9593
  · exact area9685
  · exact area9748
  · exact area9882
  · exact area9978
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0233
