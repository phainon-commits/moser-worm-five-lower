import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0211
def c11734 : Cut := ⟨11734,[(56593902016227524,58951981266903670),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-7534522176590841,-7265432098855454),(0,1359848396685639),(-2152720621883098,0)]⟩
def f11734 : AnnotatedLeaf := [⟨⟨28690245264585216,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨24715906987450368,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨18651441785892352,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩]
def t11734 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done))) .done))
def c12771 : Cut := ⟨12771,[(70152857707615368,70742377520284405),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f12771 : AnnotatedLeaf := [⟨⟨58525588555907584,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨1678440116941312,[0, 9, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨11853565365079040,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩]
def t12771 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,3) (.branch (0,3) .done (.branch (1,1) .done .done)) .done)) .done))
def c15966 : Cut := ⟨15966,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6856489039731553),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15966 : AnnotatedLeaf := [⟨⟨8577273563892224,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨39554637362046976,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨23925683111988736,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t15966 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (2,0) .done .done))) .done)))
def c17143 : Cut := ⟨17143,[(2358079250676146,4716158501352293),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7803612254326226,8072702332061613),(-14958332363542032,-13598483966856393),(9687242798473936,9956332876209323),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17143 : AnnotatedLeaf := [⟨⟨24731446827778816,[7, 0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨41735214758785280,[7, 0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨5590932451363840,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩]
def t17143 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,1) .done (.branch (1,1) (.branch (0,0) (.branch (2,1) .done .done) .done) .done))) .done)
def c18378 : Cut := ⟨18378,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18378 : AnnotatedLeaf := [⟨⟨42466379447522048,[7, 1, 8, 5, 0, 2]⟩,.terminal⟩,⟨⟨12948915767527168,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨16642298822878720,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩]
def t18378 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done (.branch (1,0) (.branch (2,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done) .done)) .done)
def c20119 : Cut := ⟨20119,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20119 : AnnotatedLeaf := [⟨⟨16604247725704448,[1, 11, 6, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨41965471710555904,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨13487874601667584,[6, 4, 7, 0, 2, 8, 1]⟩,.terminal⟩]
def t20119 : CornerProof.Search := (.branch (0,3) (.branch (0,1) .done (.branch (2,1) (.branch (1,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done)) .done)
def c25851 : Cut := ⟨25851,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f25851 : AnnotatedLeaf := [⟨⟨46625362855324672,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨16054257025244672,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨9377974157358592,[2, 1, 11, 3, 5, 4, 0, 9, 6]⟩,.terminal⟩]
def t25851 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)) .done))
def c26382 : Cut := ⟨26382,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f26382 : AnnotatedLeaf := [⟨⟨10370913657369344,[4, 7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨40065051740298752,[0, 2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨21621628640259840,[4, 7, 0, 9, 8, 5, 1]⟩,.terminal⟩]
def t26382 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done)))
def cuts : List Cut := [c11734,c12771,c15966,c17143,c18378,c20119,c25851,c26382]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11734,t11734,c11734.box),(f12771,t12771,c12771.box),(f15966,t15966,c15966.box),(f17143,t17143,c17143.box),(f18378,t18378,c18378.box),(f20119,t20119,c20119.box),(f25851,t25851,c25851.box),(f26382,t26382,c26382.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11734 : FifthStrict.CornerKernel.rawCheck f11734 t11734 c11734.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11734 : StrictCut c11734 := physical c11734 f11734 t11734 check11734
theorem check12771 : FifthStrict.CornerKernel.rawCheck f12771 t12771 c12771.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12771 : StrictCut c12771 := physical c12771 f12771 t12771 check12771
theorem check15966 : FifthStrict.CornerKernel.rawCheck f15966 t15966 c15966.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15966 : StrictCut c15966 := physical c15966 f15966 t15966 check15966
theorem check17143 : FifthStrict.CornerKernel.rawCheck f17143 t17143 c17143.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17143 : StrictCut c17143 := physical c17143 f17143 t17143 check17143
theorem check18378 : FifthStrict.CornerKernel.rawCheck f18378 t18378 c18378.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18378 : StrictCut c18378 := physical c18378 f18378 t18378 check18378
theorem check20119 : FifthStrict.CornerKernel.rawCheck f20119 t20119 c20119.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20119 : StrictCut c20119 := physical c20119 f20119 t20119 check20119
theorem check25851 : FifthStrict.CornerKernel.rawCheck f25851 t25851 c25851.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25851 : StrictCut c25851 := physical c25851 f25851 t25851 check25851
theorem check26382 : FifthStrict.CornerKernel.rawCheck f26382 t26382 c26382.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26382 : StrictCut c26382 := physical c26382 f26382 t26382 check26382
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11734
  · exact area12771
  · exact area15966
  · exact area17143
  · exact area18378
  · exact area20119
  · exact area25851
  · exact area26382
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0211
