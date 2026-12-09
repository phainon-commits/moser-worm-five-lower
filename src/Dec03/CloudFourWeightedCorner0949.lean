import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0949
def c7531 : Cut := ⟨7531,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,14148475504056880),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f7531 : AnnotatedLeaf := [⟨⟨4711885129356076,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23745258939212465,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16709916898240876,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11654633306104116,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15235899765014400,[0, 9, 6, 2, 7, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t7531 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,2) (.branch (1,1) .done .done) .done)) .done)) .done)
def c7892 : Cut := ⟨7892,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7892 : AnnotatedLeaf := [⟨⟨3038919861294643,[4, 12, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24635253740332365,[2, 1, 11, 5, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26147450950047807,[2, 7, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨9052363873820054,[4, 6, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9183605612433064,[2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t7892 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) (.branch (1,0) (.branch (1,3) .done .done) (.branch (2,1) (.branch (1,3) .done .done) .done)))
def c8124 : Cut := ⟨8124,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f8124 : AnnotatedLeaf := [⟨⟨11284901611755053,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8361796102305088,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4998952640055203,[0, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25112148047382753,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22299795636429835,[0, 8, 5, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t8124 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (1,1) .done (.branch (0,0) (.branch (2,1) .done .done) .done))) .done))
def c9284 : Cut := ⟨9284,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9284 : AnnotatedLeaf := [⟨⟨726256240517289,[0, 9, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31058140387281141,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16148319970262814,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16764579717020454,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7360297722846235,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t9284 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,0) (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done)) .done)
def c9624 : Cut := ⟨9624,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f9624 : AnnotatedLeaf := [⟨⟨24505903729735633,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7403422607610866,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14746688797530297,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11991637089759498,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13409941813291639,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t9624 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (0,0) .done (.branch (2,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done))) .done) .done)
def c9626 : Cut := ⟨9626,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f9626 : AnnotatedLeaf := [⟨⟨7519851459097648,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13706393803101496,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4831433717065147,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30034505668726550,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15965409389937093,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9626 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,1) .done .done)) .done)) .done))
def c10153 : Cut := ⟨10153,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f10153 : AnnotatedLeaf := [⟨⟨2445067143979037,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨58166126127498744,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨815938473538547,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9488078851144835,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1142383441766770,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10153 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done .done) (.branch (2,0) .done (.branch (1,0) .done .done)))))
def c10155 : Cut := ⟨10155,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f10155 : AnnotatedLeaf := [⟨⟨2445067143979037,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨58166126127498744,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨815938473538547,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9488078851144835,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1142383441766770,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10155 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done .done) (.branch (2,0) .done (.branch (1,0) .done .done)))))
def cuts : List Cut := [c7531,c7892,c8124,c9284,c9624,c9626,c10153,c10155]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7531,t7531,c7531.box),(f7892,t7892,c7892.box),(f8124,t8124,c8124.box),(f9284,t9284,c9284.box),(f9624,t9624,c9624.box),(f9626,t9626,c9626.box),(f10153,t10153,c10153.box),(f10155,t10155,c10155.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7531 : FifthStrict.CornerKernel.rawCheck f7531 t7531 c7531.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7531 : StrictCut c7531 := physical c7531 f7531 t7531 check7531
theorem check7892 : FifthStrict.CornerKernel.rawCheck f7892 t7892 c7892.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7892 : StrictCut c7892 := physical c7892 f7892 t7892 check7892
theorem check8124 : FifthStrict.CornerKernel.rawCheck f8124 t8124 c8124.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8124 : StrictCut c8124 := physical c8124 f8124 t8124 check8124
theorem check9284 : FifthStrict.CornerKernel.rawCheck f9284 t9284 c9284.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9284 : StrictCut c9284 := physical c9284 f9284 t9284 check9284
theorem check9624 : FifthStrict.CornerKernel.rawCheck f9624 t9624 c9624.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9624 : StrictCut c9624 := physical c9624 f9624 t9624 check9624
theorem check9626 : FifthStrict.CornerKernel.rawCheck f9626 t9626 c9626.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9626 : StrictCut c9626 := physical c9626 f9626 t9626 check9626
theorem check10153 : FifthStrict.CornerKernel.rawCheck f10153 t10153 c10153.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10153 : StrictCut c10153 := physical c10153 f10153 t10153 check10153
theorem check10155 : FifthStrict.CornerKernel.rawCheck f10155 t10155 c10155.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10155 : StrictCut c10155 := physical c10155 f10155 t10155 check10155
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7531
  · exact area7892
  · exact area8124
  · exact area9284
  · exact area9624
  · exact area9626
  · exact area10153
  · exact area10155
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0949
