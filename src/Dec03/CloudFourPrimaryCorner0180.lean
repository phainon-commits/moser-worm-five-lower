import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0180
def c32080 : Cut := ⟨32080,[(4716158501352293,9432317002704587),(438602740625763297,452751216129820178),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32080 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32080 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done)) .done)
def c32419 : Cut := ⟨32419,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f32419 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32419 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done) .done)
def c2268 : Cut := ⟨2268,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-8562413667478717,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5702759048919600),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]⟩
def f2268 : AnnotatedLeaf := [⟨⟨63371875965320704,[2, 1, 3, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨8685718072607232,[2, 1, 3, 12, 0, 9]⟩,.terminal⟩]
def t2268 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (2,1) .done (.branch (2,3) (.branch (0,0) .done .done) .done))) .done)
def c4635 : Cut := ⟨4635,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8254334306473318,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-101501047537765)]⟩
def f4635 : AnnotatedLeaf := [⟨⟨14745155655436032,[1, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨57312438382491904,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩]
def t4635 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done))))
def c5616 : Cut := ⟨5616,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9186420182056185),(-5439393586742557,-2719696793371279),(-4305441243766195,-2645639240810827)]⟩
def f5616 : AnnotatedLeaf := [⟨⟨68313348742398976,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨3744245295528960,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩]
def t5616 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,3) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)))
def c6881 : Cut := ⟨6881,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f6881 : AnnotatedLeaf := [⟨⟨67055101974608640,[7, 0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨5002492063319296,[0, 2, 10, 1, 4, 7]⟩,.terminal⟩]
def t6881 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done))
def c9981 : Cut := ⟨9981,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9981 : AnnotatedLeaf := [⟨⟨38757045898127616,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨33300548139800320,[7, 0, 2, 8, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t9981 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)))
def c10901 : Cut := ⟨10901,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f10901 : AnnotatedLeaf := [⟨⟨58032514182835456,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨14025079855092480,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t10901 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)))
def cuts : List Cut := [c32080,c32419,c2268,c4635,c5616,c6881,c9981,c10901]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32080,t32080,c32080.box),(f32419,t32419,c32419.box),(f2268,t2268,c2268.box),(f4635,t4635,c4635.box),(f5616,t5616,c5616.box),(f6881,t6881,c6881.box),(f9981,t9981,c9981.box),(f10901,t10901,c10901.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32080 : FifthStrict.CornerKernel.rawCheck f32080 t32080 c32080.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32080 : StrictCut c32080 := physical c32080 f32080 t32080 check32080
theorem check32419 : FifthStrict.CornerKernel.rawCheck f32419 t32419 c32419.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32419 : StrictCut c32419 := physical c32419 f32419 t32419 check32419
theorem check2268 : FifthStrict.CornerKernel.rawCheck f2268 t2268 c2268.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2268 : StrictCut c2268 := physical c2268 f2268 t2268 check2268
theorem check4635 : FifthStrict.CornerKernel.rawCheck f4635 t4635 c4635.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4635 : StrictCut c4635 := physical c4635 f4635 t4635 check4635
theorem check5616 : FifthStrict.CornerKernel.rawCheck f5616 t5616 c5616.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5616 : StrictCut c5616 := physical c5616 f5616 t5616 check5616
theorem check6881 : FifthStrict.CornerKernel.rawCheck f6881 t6881 c6881.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6881 : StrictCut c6881 := physical c6881 f6881 t6881 check6881
theorem check9981 : FifthStrict.CornerKernel.rawCheck f9981 t9981 c9981.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9981 : StrictCut c9981 := physical c9981 f9981 t9981 check9981
theorem check10901 : FifthStrict.CornerKernel.rawCheck f10901 t10901 c10901.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10901 : StrictCut c10901 := physical c10901 f10901 t10901 check10901
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32080
  · exact area32419
  · exact area2268
  · exact area4635
  · exact area5616
  · exact area6881
  · exact area9981
  · exact area10901
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0180
