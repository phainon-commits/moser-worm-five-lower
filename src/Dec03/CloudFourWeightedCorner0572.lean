import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0572
def c12481 : Cut := ⟨12481,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f12481 : AnnotatedLeaf := [⟨⟨404469003110084,[0, 9, 5, 1, 3, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨204025240853275,[0, 2, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨489680350651666,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨48175224773471229,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨22784194669841680,[0, 2, 1, 3, 7]⟩,.terminal⟩]
def t12481 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c12937 : Cut := ⟨12937,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f12937 : AnnotatedLeaf := [⟨⟨15541783227357305,[12, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨3793654051815601,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10670275039696008,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨34629982903240381,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨7421898815818639,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12937 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c12947 : Cut := ⟨12947,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12947 : AnnotatedLeaf := [⟨⟨8002131934707034,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨954959766176674,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29045094836586877,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨18511861440577716,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨15543546059879632,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12947 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c12985 : Cut := ⟨12985,[(0,9432317002704587),(431528502873734856,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,6458161865649291)]⟩
def f12985 : AnnotatedLeaf := [⟨⟨36415443729110275,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2750494497293464,[0, 6, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7137429853497605,[9, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨10539893535310898,[6, 1, 7, 4, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15214332422715690,[8, 9, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t12985 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def c13026 : Cut := ⟨13026,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8605180570116168,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f13026 : AnnotatedLeaf := [⟨⟨10419129763504537,[0, 9, 6, 2, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11019279305732742,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25361996585782193,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10717352294163895,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14539836088744567,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t13026 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (0,0) .done .done)))
def c13043 : Cut := ⟨13043,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f13043 : AnnotatedLeaf := [⟨⟨13937700120883819,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨11302658825408755,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2541161419464599,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37346469672195971,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6929603999974789,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t13043 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done .done)))
def c13078 : Cut := ⟨13078,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f13078 : AnnotatedLeaf := [⟨⟨9818201792906143,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15797186500847315,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19815582503729336,[6, 2, 7, 10, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨294623037959003,[6, 2, 7, 10, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26332000202486136,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13078 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c13206 : Cut := ⟨13206,[(16506554754733027,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f13206 : AnnotatedLeaf := [⟨⟨7236172457041833,[8, 0, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨965064257508360,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨4993161798574778,[9, 6, 1, 4, 0]⟩,.terminal⟩,⟨⟨4177915222869428,[9, 5, 6, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨54685280301933534,[9, 5, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t13206 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done .done) (.branch (2,3) .done .done))
def cuts : List Cut := [c12481,c12937,c12947,c12985,c13026,c13043,c13078,c13206]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12481,t12481,c12481.box),(f12937,t12937,c12937.box),(f12947,t12947,c12947.box),(f12985,t12985,c12985.box),(f13026,t13026,c13026.box),(f13043,t13043,c13043.box),(f13078,t13078,c13078.box),(f13206,t13206,c13206.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12481 : FifthStrict.CornerKernel.rawCheck f12481 t12481 c12481.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12481 : StrictCut c12481 := physical c12481 f12481 t12481 check12481
theorem check12937 : FifthStrict.CornerKernel.rawCheck f12937 t12937 c12937.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12937 : StrictCut c12937 := physical c12937 f12937 t12937 check12937
theorem check12947 : FifthStrict.CornerKernel.rawCheck f12947 t12947 c12947.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12947 : StrictCut c12947 := physical c12947 f12947 t12947 check12947
theorem check12985 : FifthStrict.CornerKernel.rawCheck f12985 t12985 c12985.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12985 : StrictCut c12985 := physical c12985 f12985 t12985 check12985
theorem check13026 : FifthStrict.CornerKernel.rawCheck f13026 t13026 c13026.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13026 : StrictCut c13026 := physical c13026 f13026 t13026 check13026
theorem check13043 : FifthStrict.CornerKernel.rawCheck f13043 t13043 c13043.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13043 : StrictCut c13043 := physical c13043 f13043 t13043 check13043
theorem check13078 : FifthStrict.CornerKernel.rawCheck f13078 t13078 c13078.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13078 : StrictCut c13078 := physical c13078 f13078 t13078 check13078
theorem check13206 : FifthStrict.CornerKernel.rawCheck f13206 t13206 c13206.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13206 : StrictCut c13206 := physical c13206 f13206 t13206 check13206
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12481
  · exact area12937
  · exact area12947
  · exact area12985
  · exact area13026
  · exact area13043
  · exact area13078
  · exact area13206
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0572
