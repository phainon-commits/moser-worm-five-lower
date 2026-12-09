import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0184
def c15614 : Cut := ⟨15614,[(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f15614 : AnnotatedLeaf := [⟨⟨43619177664111616,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨16905438136158464,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨11532978237657856,[4, 7, 0, 9, 2, 5, 1, 11]⟩,.terminal⟩]
def t15614 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done) .done)
def c15616 : Cut := ⟨15616,[(0,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f15616 : AnnotatedLeaf := [⟨⟨12286553764429824,[0, 9, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨44965343778465024,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨14805696495033088,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩]
def t15616 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)) .done)
def c16265 : Cut := ⟨16265,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f16265 : AnnotatedLeaf := [⟨⟨15171891972880128,[4, 0, 6, 2, 7, 10, 1, 11]⟩,.terminal⟩,⟨⟨45636142514396672,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨11249559550651136,[11, 4, 0, 6, 2, 10, 1]⟩,.terminal⟩]
def t16265 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (1,3) .done .done) .done) .done) .done))
def c17716 : Cut := ⟨17716,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-218738753037474)]⟩
def f17716 : AnnotatedLeaf := [⟨⟨9773397942554880,[2, 7, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨16389578233151232,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨45894617862221824,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩]
def t17716 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done) .done)
def c19867 : Cut := ⟨19867,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f19867 : AnnotatedLeaf := [⟨⟨20391376249388032,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨17003187598159360,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨34663030190380544,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩]
def t19867 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,1) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)) .done)
def c20667 : Cut := ⟨20667,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f20667 : AnnotatedLeaf := [⟨⟨49278397327825152,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨17055138570161152,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨5724058139941632,[2, 1, 11, 3, 5, 4, 0, 9, 6]⟩,.terminal⟩]
def t20667 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)))
def c20797 : Cut := ⟨20797,[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f20797 : AnnotatedLeaf := [⟨⟨42374719212364032,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨19990971083273728,[0, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨9691903742290176,[0, 6, 1, 4, 8]⟩,.terminal⟩]
def t20797 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (1,3) (.branch (0,0) .done (.branch (1,1) .done .done)) .done) .done) .done)
def c20800 : Cut := ⟨20800,[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20800 : AnnotatedLeaf := [⟨⟨42374719212364032,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨19990971083273728,[0, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨9691903742290176,[0, 6, 1, 4, 8]⟩,.terminal⟩]
def t20800 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (1,3) (.branch (0,0) .done (.branch (1,1) .done .done)) .done) .done) .done)
def cuts : List Cut := [c15614,c15616,c16265,c17716,c19867,c20667,c20797,c20800]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15614,t15614,c15614.box),(f15616,t15616,c15616.box),(f16265,t16265,c16265.box),(f17716,t17716,c17716.box),(f19867,t19867,c19867.box),(f20667,t20667,c20667.box),(f20797,t20797,c20797.box),(f20800,t20800,c20800.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15614 : FifthStrict.CornerKernel.rawCheck f15614 t15614 c15614.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15614 : StrictCut c15614 := physical c15614 f15614 t15614 check15614
theorem check15616 : FifthStrict.CornerKernel.rawCheck f15616 t15616 c15616.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15616 : StrictCut c15616 := physical c15616 f15616 t15616 check15616
theorem check16265 : FifthStrict.CornerKernel.rawCheck f16265 t16265 c16265.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16265 : StrictCut c16265 := physical c16265 f16265 t16265 check16265
theorem check17716 : FifthStrict.CornerKernel.rawCheck f17716 t17716 c17716.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17716 : StrictCut c17716 := physical c17716 f17716 t17716 check17716
theorem check19867 : FifthStrict.CornerKernel.rawCheck f19867 t19867 c19867.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19867 : StrictCut c19867 := physical c19867 f19867 t19867 check19867
theorem check20667 : FifthStrict.CornerKernel.rawCheck f20667 t20667 c20667.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20667 : StrictCut c20667 := physical c20667 f20667 t20667 check20667
theorem check20797 : FifthStrict.CornerKernel.rawCheck f20797 t20797 c20797.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20797 : StrictCut c20797 := physical c20797 f20797 t20797 check20797
theorem check20800 : FifthStrict.CornerKernel.rawCheck f20800 t20800 c20800.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20800 : StrictCut c20800 := physical c20800 f20800 t20800 check20800
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15614
  · exact area15616
  · exact area16265
  · exact area17716
  · exact area19867
  · exact area20667
  · exact area20797
  · exact area20800
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0184
