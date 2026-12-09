import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0982
def c15957 : Cut := ⟨15957,[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15957 : AnnotatedLeaf := [⟨⟨28511280002220514,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨25100379529066885,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18445934506640535,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩]
def t15957 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) (.branch (2,3) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done))) .done)
def c16150 : Cut := ⟨16150,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-12918559768513574,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16150 : AnnotatedLeaf := [⟨⟨5761880647503057,[6, 2, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨56432326740073949,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9863386650350929,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16150 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)))))
def c16572 : Cut := ⟨16572,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-2719696793371279,0),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f16572 : AnnotatedLeaf := [⟨⟨36483037283139960,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14035831192801319,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21538725561986656,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩]
def t16572 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) .done .done)))) .done) .done) .done)
def c17227 : Cut := ⟨17227,[(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f17227 : AnnotatedLeaf := [⟨⟨26093754495661872,[0, 9, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10552219923519808,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨35411619618746255,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t17227 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)))) .done))
def c18179 : Cut := ⟨18179,[(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18179 : AnnotatedLeaf := [⟨⟨2437693850669106,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨59178649030615023,[4, 0, 9, 8, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10441251156643805,[0, 9, 2, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t18179 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (2,0) (.branch (0,0) (.branch (0,1) (.branch (1,3) (.branch (2,1) .done .done) .done) .done) .done) .done)) .done)
def c18213 : Cut := ⟨18213,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18213 : AnnotatedLeaf := [⟨⟨28506847739611242,[0, 9, 2, 8, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7406352613499637,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36144393684817056,[0, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18213 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)))) .done)
def c19407 : Cut := ⟨19407,[(61310060517579817,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19407 : AnnotatedLeaf := [⟨⟨20358577311645360,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10807468458016450,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40891548268266125,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19407 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) .done .done))))) .done) .done)
def c19944 : Cut := ⟨19944,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19944 : AnnotatedLeaf := [⟨⟨31335207528906903,[0, 5, 6, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6424330392902919,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34298056116118112,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩]
def t19944 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (1,1) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) .done .done)))) .done) .done) .done)
def cuts : List Cut := [c15957,c16150,c16572,c17227,c18179,c18213,c19407,c19944]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15957,t15957,c15957.box),(f16150,t16150,c16150.box),(f16572,t16572,c16572.box),(f17227,t17227,c17227.box),(f18179,t18179,c18179.box),(f18213,t18213,c18213.box),(f19407,t19407,c19407.box),(f19944,t19944,c19944.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15957 : FifthStrict.CornerKernel.rawCheck f15957 t15957 c15957.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15957 : StrictCut c15957 := physical c15957 f15957 t15957 check15957
theorem check16150 : FifthStrict.CornerKernel.rawCheck f16150 t16150 c16150.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16150 : StrictCut c16150 := physical c16150 f16150 t16150 check16150
theorem check16572 : FifthStrict.CornerKernel.rawCheck f16572 t16572 c16572.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16572 : StrictCut c16572 := physical c16572 f16572 t16572 check16572
theorem check17227 : FifthStrict.CornerKernel.rawCheck f17227 t17227 c17227.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17227 : StrictCut c17227 := physical c17227 f17227 t17227 check17227
theorem check18179 : FifthStrict.CornerKernel.rawCheck f18179 t18179 c18179.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18179 : StrictCut c18179 := physical c18179 f18179 t18179 check18179
theorem check18213 : FifthStrict.CornerKernel.rawCheck f18213 t18213 c18213.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18213 : StrictCut c18213 := physical c18213 f18213 t18213 check18213
theorem check19407 : FifthStrict.CornerKernel.rawCheck f19407 t19407 c19407.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19407 : StrictCut c19407 := physical c19407 f19407 t19407 check19407
theorem check19944 : FifthStrict.CornerKernel.rawCheck f19944 t19944 c19944.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19944 : StrictCut c19944 := physical c19944 f19944 t19944 check19944
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15957
  · exact area16150
  · exact area16572
  · exact area17227
  · exact area18179
  · exact area18213
  · exact area19407
  · exact area19944
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0982
