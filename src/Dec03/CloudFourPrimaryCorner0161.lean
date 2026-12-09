import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0161
def c7414 : Cut := ⟨7414,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f7414 : AnnotatedLeaf := [⟨⟨1901708213907200,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨48365857628021248,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨217302234995968,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨21572725961003520,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩]
def t7414 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done) .done)
def c7994 : Cut := ⟨7994,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7994 : AnnotatedLeaf := [⟨⟨42735795314569728,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨11876787096818944,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨3797305235165696,[6, 2, 7, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨13647706391373568,[3, 4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩]
def t7994 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done)
def c8234 : Cut := ⟨8234,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f8234 : AnnotatedLeaf := [⟨⟨55022743788356608,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨3259659996451840,[4, 0, 8, 5, 3, 1, 6]⟩,.terminal⟩,⟨⟨11038933567939840,[6, 4, 7, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨2736256685179648,[6, 4, 7, 0, 2, 8, 3, 1]⟩,.terminal⟩]
def t8234 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done .done))))
def c8503 : Cut := ⟨8503,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f8503 : AnnotatedLeaf := [⟨⟨9005485007614976,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨49805242495738112,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨10454995666273536,[6, 2, 1, 11, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨2791870868301312,[6, 2, 7, 1, 11, 12, 0, 9]⟩,.terminal⟩]
def t8503 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done)
def c8557 : Cut := ⟨8557,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8557 : AnnotatedLeaf := [⟨⟨10424807390374912,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨47883468148536320,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12888720352441344,[9, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨860598146575360,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩]
def t8557 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done))
def c9301 : Cut := ⟨9301,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8548502948949695,-6458161865649292),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-269202127294116)]⟩
def f9301 : AnnotatedLeaf := [⟨⟨10581043070176768,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨14879639028366592,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨29170730605762816,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨17426181333621760,[4, 6, 2, 1, 8]⟩,.terminal⟩]
def t9301 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (1,1) .done .done) .done)) .done)
def c9306 : Cut := ⟨9306,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9306 : AnnotatedLeaf := [⟨⟨10581859503002368,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨14879764552067840,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨29169797682726400,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨17426172300131328,[4, 6, 2, 1, 8]⟩,.terminal⟩]
def t9306 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (1,1) .done .done) .done)) .done)
def c9307 : Cut := ⟨9307,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f9307 : AnnotatedLeaf := [⟨⟨10581859502999040,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨14879764552067840,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨29169797682729472,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨17426172300131584,[4, 6, 2, 1, 8]⟩,.terminal⟩]
def t9307 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (1,1) .done .done) .done)) .done)
def cuts : List Cut := [c7414,c7994,c8234,c8503,c8557,c9301,c9306,c9307]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7414,t7414,c7414.box),(f7994,t7994,c7994.box),(f8234,t8234,c8234.box),(f8503,t8503,c8503.box),(f8557,t8557,c8557.box),(f9301,t9301,c9301.box),(f9306,t9306,c9306.box),(f9307,t9307,c9307.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7414 : FifthStrict.CornerKernel.rawCheck f7414 t7414 c7414.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7414 : StrictCut c7414 := physical c7414 f7414 t7414 check7414
theorem check7994 : FifthStrict.CornerKernel.rawCheck f7994 t7994 c7994.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7994 : StrictCut c7994 := physical c7994 f7994 t7994 check7994
theorem check8234 : FifthStrict.CornerKernel.rawCheck f8234 t8234 c8234.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8234 : StrictCut c8234 := physical c8234 f8234 t8234 check8234
theorem check8503 : FifthStrict.CornerKernel.rawCheck f8503 t8503 c8503.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8503 : StrictCut c8503 := physical c8503 f8503 t8503 check8503
theorem check8557 : FifthStrict.CornerKernel.rawCheck f8557 t8557 c8557.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8557 : StrictCut c8557 := physical c8557 f8557 t8557 check8557
theorem check9301 : FifthStrict.CornerKernel.rawCheck f9301 t9301 c9301.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9301 : StrictCut c9301 := physical c9301 f9301 t9301 check9301
theorem check9306 : FifthStrict.CornerKernel.rawCheck f9306 t9306 c9306.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9306 : StrictCut c9306 := physical c9306 f9306 t9306 check9306
theorem check9307 : FifthStrict.CornerKernel.rawCheck f9307 t9307 c9307.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9307 : StrictCut c9307 := physical c9307 f9307 t9307 check9307
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7414
  · exact area7994
  · exact area8234
  · exact area8503
  · exact area8557
  · exact area9301
  · exact area9306
  · exact area9307
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0161
