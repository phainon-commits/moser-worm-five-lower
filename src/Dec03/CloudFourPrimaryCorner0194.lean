import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0194
def c1073 : Cut := ⟨1073,[(9432317002704587,11790396253380733),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(9687242798473936,10669848973812738),(-16318180760227671,-14958332363542032),(11654609671213271,12916323731298582),(-5439393586742557,-4759469388399738),(0,2152720621883097)]⟩
def f1073 : AnnotatedLeaf := [⟨⟨37737102082998528,[0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14068031713424896,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨4636638266089728,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨9611551689886208,[2, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨963663860551936,[2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨5040606424976640,[2, 7, 10, 1, 5]⟩,.terminal⟩]
def t1073 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (0,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)) .done)
def c1164 : Cut := ⟨1164,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(1359848396685639,2039772595028458),(-7534522176590841,-6458161865649292),(-339962099171410,0),(-2152720621883098,-1076360310941549)]⟩
def f1164 : AnnotatedLeaf := [⟨⟨9509011322081536,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨16574035909009408,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17811921207631360,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3393308058110208,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨875407876509184,[7, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23893909664586240,[1, 8, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩]
def t1164 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done))
def c1165 : Cut := ⟨1165,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2152720621883098,0)]⟩
def f1165 : AnnotatedLeaf := [⟨⟨53195488373576704,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1479549049604096,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨584308603950848,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6924619685235712,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1287340383294720,[7, 1, 11, 4, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8586287942265856,[2, 1, 4, 5, 0, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩]
def t1165 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (2,0) .done (.branch (0,1) .done (.branch (1,1) .done .done)))) .done)
def c1205 : Cut := ⟨1205,[(61310060517579817,62489100142917890),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-6054526749046212,-5919981710178518),(2719696793371278,3949122926432104),(-6458161865649292,-6323616826781599),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1205 : AnnotatedLeaf := [⟨⟨9125923730040320,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19763124175460608,[0, 2, 10, 1, 4, 5]⟩,.terminal⟩,⟨⟨17561881391810048,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6258248133712128,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1071927050076928,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨18276489556827904,[1, 5, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t1205 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done))
def c1445 : Cut := ⟨1445,[(70447617613949886,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-8879972565267777,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f1445 : AnnotatedLeaf := [⟨⟨21881532031413248,[6, 2, 7, 1, 8, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17236728961311488,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13717727996413184,[6, 2, 7, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11405315226228736,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4027470116515840,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨3788819706045440,[6, 2, 10, 1, 5, 4, 0]⟩,(.rotate 6 .terminal)⟩]
def t1445 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (1,1) .done (.branch (2,0) (.branch (0,1) .done .done) .done)) .done))
def c1989 : Cut := ⟨1989,[(71331897332953441,71921417145622478),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(-3399620991714099,-2719696793371279),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f1989 : AnnotatedLeaf := [⟨⟨8817180853836032,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16536431010769664,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24441248889480704,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16636933963534592,[6, 2, 7, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 2 8 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)) .terminal)⟩,⟨⟨883845380687872,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4741953939619072,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩]
def t1989 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,1) .done .done) .done))))
def c2028 : Cut := ⟨2028,[(73100456770960552,73689976583629588),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f2028 : AnnotatedLeaf := [⟨⟨2405094195692544,[6, 2, 7, 10, 1, 11, 3, 8, 5, 12, 0, 9]⟩,(.cut 1 7 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11688038965828608,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17152439054509568,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15312660285357568,[6, 2, 7, 10, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23178015707702016,[6, 2, 7, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2321345828837632,[6, 2, 7, 10, 1, 11, 3, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2028 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done) .done)
def c2058 : Cut := ⟨2058,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-2719696793371279,-2379734694199870),(-4305441243766195,-3229080932824647)]⟩
def f2058 : AnnotatedLeaf := [⟨⟨3807024566464512,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46511325877987584,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12088631384884992,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1567632324284928,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1347393075227904,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6735586809078016,[6, 2, 7, 10, 1, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t2058 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)))
def cuts : List Cut := [c1073,c1164,c1165,c1205,c1445,c1989,c2028,c2058]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1073,t1073,c1073.box),(f1164,t1164,c1164.box),(f1165,t1165,c1165.box),(f1205,t1205,c1205.box),(f1445,t1445,c1445.box),(f1989,t1989,c1989.box),(f2028,t2028,c2028.box),(f2058,t2058,c2058.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1073 : FifthStrict.CornerKernel.rawCheck f1073 t1073 c1073.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1073 : StrictCut c1073 := physical c1073 f1073 t1073 check1073
theorem check1164 : FifthStrict.CornerKernel.rawCheck f1164 t1164 c1164.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1164 : StrictCut c1164 := physical c1164 f1164 t1164 check1164
theorem check1165 : FifthStrict.CornerKernel.rawCheck f1165 t1165 c1165.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1165 : StrictCut c1165 := physical c1165 f1165 t1165 check1165
theorem check1205 : FifthStrict.CornerKernel.rawCheck f1205 t1205 c1205.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1205 : StrictCut c1205 := physical c1205 f1205 t1205 check1205
theorem check1445 : FifthStrict.CornerKernel.rawCheck f1445 t1445 c1445.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1445 : StrictCut c1445 := physical c1445 f1445 t1445 check1445
theorem check1989 : FifthStrict.CornerKernel.rawCheck f1989 t1989 c1989.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1989 : StrictCut c1989 := physical c1989 f1989 t1989 check1989
theorem check2028 : FifthStrict.CornerKernel.rawCheck f2028 t2028 c2028.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2028 : StrictCut c2028 := physical c2028 f2028 t2028 check2028
theorem check2058 : FifthStrict.CornerKernel.rawCheck f2058 t2058 c2058.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2058 : StrictCut c2058 := physical c2058 f2058 t2058 check2058
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1073
  · exact area1164
  · exact area1165
  · exact area1205
  · exact area1445
  · exact area1989
  · exact area2028
  · exact area2058
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0194
