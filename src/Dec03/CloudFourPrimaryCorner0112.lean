import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0112
def c1162 : Cut := ⟨1162,[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,14148475504056880),(10878787173485113,16318180760227669),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-7575404773144199,0)]⟩
def f1162 : AnnotatedLeaf := [⟨⟨27368213058490368,[2, 1, 5, 0]⟩,.terminal⟩,⟨⟨1373667376286720,[2, 7, 3, 5, 0]⟩,.terminal⟩,⟨⟨36505186719264512,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6810526883886336,[0, 2, 3, 4, 5]⟩,.terminal⟩]
def t1162 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c1189 : Cut := ⟨1189,[(58951981266903670,60131020892241743),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-5112711476972357),(1359848396685639,2719696793371278),(-10686701803906328,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1189 : AnnotatedLeaf := [⟨⟨8239818023334656,[1, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23628381004972288,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17037493130619136,[3, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23151901879001856,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩]
def t1189 : CornerProof.Search := (.branch (0,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)
def c1190 : Cut := ⟨1190,[(58951981266903670,60131020892241743),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-5112711476972357),(1359848396685639,2719696793371278),(-10686701803906328,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f1190 : AnnotatedLeaf := [⟨⟨8239818023334656,[1, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23628381004972288,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17037493130619136,[3, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23151901879001856,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩]
def t1190 : CornerProof.Search := (.branch (0,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)
def c1221 : Cut := ⟨1221,[(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-4036351166030808),(0,1359848396685639),(-6458161865649292,-4673326966671192),(0,2719696793371278),(-2152720621883098,0)]⟩
def f1221 : AnnotatedLeaf := [⟨⟨6909108028499712,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨45864518623806208,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10475400395547136,[3, 4, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8808566990074880,[2, 1, 8, 4, 5, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩]
def t1221 : CornerProof.Search := (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)
def c1262 : Cut := ⟨1262,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-6189071787913905),(6799241983428195,7479166181771014),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f1262 : AnnotatedLeaf := [⟨⟨24375977622895360,[7, 1, 3, 4, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17999653223017216,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16767437041987840,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12914526150027520,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t1262 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c1399 : Cut := ⟨1399,[(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8745427526400083,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f1399 : AnnotatedLeaf := [⟨⟨23358750170981120,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18776783425822976,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17483528854871808,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12438531586252032,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩]
def t1399 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))
def c1492 : Cut := ⟨1492,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-7534522176590841,-7265432098855454),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f1492 : AnnotatedLeaf := [⟨⟨31229983346865920,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨17992719324038656,[0, 6, 2, 7, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨13189828804794112,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨9645062562229248,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩]
def t1492 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)
def c1525 : Cut := ⟨1525,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-12791488273083515,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f1525 : AnnotatedLeaf := [⟨⟨23358750170981120,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18776783425822976,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17483528854871808,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12438531586252032,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩]
def t1525 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def cuts : List Cut := [c1162,c1189,c1190,c1221,c1262,c1399,c1492,c1525]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1162,t1162,c1162.box),(f1189,t1189,c1189.box),(f1190,t1190,c1190.box),(f1221,t1221,c1221.box),(f1262,t1262,c1262.box),(f1399,t1399,c1399.box),(f1492,t1492,c1492.box),(f1525,t1525,c1525.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1162 : FifthStrict.CornerKernel.rawCheck f1162 t1162 c1162.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1162 : StrictCut c1162 := physical c1162 f1162 t1162 check1162
theorem check1189 : FifthStrict.CornerKernel.rawCheck f1189 t1189 c1189.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1189 : StrictCut c1189 := physical c1189 f1189 t1189 check1189
theorem check1190 : FifthStrict.CornerKernel.rawCheck f1190 t1190 c1190.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1190 : StrictCut c1190 := physical c1190 f1190 t1190 check1190
theorem check1221 : FifthStrict.CornerKernel.rawCheck f1221 t1221 c1221.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1221 : StrictCut c1221 := physical c1221 f1221 t1221 check1221
theorem check1262 : FifthStrict.CornerKernel.rawCheck f1262 t1262 c1262.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1262 : StrictCut c1262 := physical c1262 f1262 t1262 check1262
theorem check1399 : FifthStrict.CornerKernel.rawCheck f1399 t1399 c1399.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1399 : StrictCut c1399 := physical c1399 f1399 t1399 check1399
theorem check1492 : FifthStrict.CornerKernel.rawCheck f1492 t1492 c1492.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1492 : StrictCut c1492 := physical c1492 f1492 t1492 check1492
theorem check1525 : FifthStrict.CornerKernel.rawCheck f1525 t1525 c1525.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1525 : StrictCut c1525 := physical c1525 f1525 t1525 check1525
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1162
  · exact area1189
  · exact area1190
  · exact area1221
  · exact area1262
  · exact area1399
  · exact area1492
  · exact area1525
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0112
