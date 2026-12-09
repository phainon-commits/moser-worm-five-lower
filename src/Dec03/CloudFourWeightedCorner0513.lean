import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0513
def c3481 : Cut := ⟨3481,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f3481 : AnnotatedLeaf := [⟨⟨17836908189402798,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨28511328136693332,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4629931937986513,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21079425773845291,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t3481 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c3592 : Cut := ⟨3592,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3592 : AnnotatedLeaf := [⟨⟨33567604355755569,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨923259685927610,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11726099679309062,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25840630316935693,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t3592 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def c3620 : Cut := ⟨3620,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-8610882487532389,-8341792409797002),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f3620 : AnnotatedLeaf := [⟨⟨7838726272350153,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8246590989171410,[9, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7893159083235129,[6, 2, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨48079117693171243,[9, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3620 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))
def c3704 : Cut := ⟨3704,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3704 : AnnotatedLeaf := [⟨⟨13464936241118979,[0, 9, 6, 2, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1672933634777650,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29794373982802,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨56889929788048503,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3704 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c3765 : Cut := ⟨3765,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3765 : AnnotatedLeaf := [⟨⟨10300316240781129,[6, 2, 10, 1, 11, 5, 0]⟩,(.rotate 2 .terminal)⟩,⟨⟨22066207060306450,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11000292284819228,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨28690778452021127,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩]
def t3765 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)
def c3858 : Cut := ⟨3858,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f3858 : AnnotatedLeaf := [⟨⟨3337272816199209,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14076955398467487,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27402061068109701,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27241304755151538,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3858 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def c3991 : Cut := ⟨3991,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f3991 : AnnotatedLeaf := [⟨⟨1875750974182068,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12381607096142835,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23998918315530194,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨33801317652072837,[0, 9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t3991 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done))
def c3996 : Cut := ⟨3996,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f3996 : AnnotatedLeaf := [⟨⟨1875750974182068,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12381607096142835,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨23998918315530194,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨33801317652072837,[0, 9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t3996 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done))
def cuts : List Cut := [c3481,c3592,c3620,c3704,c3765,c3858,c3991,c3996]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3481,t3481,c3481.box),(f3592,t3592,c3592.box),(f3620,t3620,c3620.box),(f3704,t3704,c3704.box),(f3765,t3765,c3765.box),(f3858,t3858,c3858.box),(f3991,t3991,c3991.box),(f3996,t3996,c3996.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3481 : FifthStrict.CornerKernel.rawCheck f3481 t3481 c3481.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3481 : StrictCut c3481 := physical c3481 f3481 t3481 check3481
theorem check3592 : FifthStrict.CornerKernel.rawCheck f3592 t3592 c3592.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3592 : StrictCut c3592 := physical c3592 f3592 t3592 check3592
theorem check3620 : FifthStrict.CornerKernel.rawCheck f3620 t3620 c3620.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3620 : StrictCut c3620 := physical c3620 f3620 t3620 check3620
theorem check3704 : FifthStrict.CornerKernel.rawCheck f3704 t3704 c3704.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3704 : StrictCut c3704 := physical c3704 f3704 t3704 check3704
theorem check3765 : FifthStrict.CornerKernel.rawCheck f3765 t3765 c3765.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3765 : StrictCut c3765 := physical c3765 f3765 t3765 check3765
theorem check3858 : FifthStrict.CornerKernel.rawCheck f3858 t3858 c3858.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3858 : StrictCut c3858 := physical c3858 f3858 t3858 check3858
theorem check3991 : FifthStrict.CornerKernel.rawCheck f3991 t3991 c3991.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3991 : StrictCut c3991 := physical c3991 f3991 t3991 check3991
theorem check3996 : FifthStrict.CornerKernel.rawCheck f3996 t3996 c3996.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3996 : StrictCut c3996 := physical c3996 f3996 t3996 check3996
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3481
  · exact area3592
  · exact area3620
  · exact area3704
  · exact area3765
  · exact area3858
  · exact area3991
  · exact area3996
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0513
