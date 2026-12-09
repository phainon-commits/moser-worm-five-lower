import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0044
def c5591 : Cut := ⟨5591,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5591 : AnnotatedLeaf := [⟨⟨30913383454272784,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41144210583655151,[0, 6, 2, 7, 10, 1, 5, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t5591 : CornerProof.Search := .done
def c5634 : Cut := ⟨5634,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f5634 : AnnotatedLeaf := [⟨⟨40252415855893778,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31805178182034157,[2, 1, 5, 12, 0, 9, 6]⟩,.terminal⟩]
def t5634 : CornerProof.Search := .done
def c5655 : Cut := ⟨5655,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f5655 : AnnotatedLeaf := [⟨⟨35802639071929160,[9, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36254954965998775,[9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t5655 : CornerProof.Search := .done
def c5662 : Cut := ⟨5662,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5662 : AnnotatedLeaf := [⟨⟨18933390799652220,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨53124203238275715,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5662 : CornerProof.Search := .done
def c5692 : Cut := ⟨5692,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5692 : AnnotatedLeaf := [⟨⟨23481340651173962,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48576253386753973,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t5692 : CornerProof.Search := .done
def c5709 : Cut := ⟨5709,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f5709 : AnnotatedLeaf := [⟨⟨38555394736523535,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33502199301404400,[9, 6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t5709 : CornerProof.Search := .done
def c5743 : Cut := ⟨5743,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f5743 : AnnotatedLeaf := [⟨⟨6294987443950403,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨65762606593977532,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t5743 : CornerProof.Search := .done
def c5748 : Cut := ⟨5748,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8879972565267777),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5748 : AnnotatedLeaf := [⟨⟨50515540063615073,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21542053974312862,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩]
def t5748 : CornerProof.Search := .done
def c5749 : Cut := ⟨5749,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8879972565267777),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5749 : AnnotatedLeaf := [⟨⟨44339509475242936,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27718084562684999,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5749 : CornerProof.Search := .done
def c5767 : Cut := ⟨5767,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-956176170421628)]⟩
def f5767 : AnnotatedLeaf := [⟨⟨33662863236527006,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38394730801400929,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t5767 : CornerProof.Search := .done
def c5768 : Cut := ⟨5768,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-345756835775951)]⟩
def f5768 : AnnotatedLeaf := [⟨⟨6196311846732458,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨65861282191195477,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t5768 : CornerProof.Search := .done
def c5861 : Cut := ⟨5861,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8600772807088868,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f5861 : AnnotatedLeaf := [⟨⟨17743873404761331,[6, 2, 1, 8, 5, 12, 0, 9]⟩,.terminal⟩,⟨⟨54313720633166604,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t5861 : CornerProof.Search := .done
def c5864 : Cut := ⟨5864,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10198862975142295,-9518938776799475),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5864 : AnnotatedLeaf := [⟨⟨24030092736554011,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48027501301373924,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5864 : CornerProof.Search := .done
def c5865 : Cut := ⟨5865,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5865 : AnnotatedLeaf := [⟨⟨24030092736554011,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48027501301373924,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5865 : CornerProof.Search := .done
def c5877 : Cut := ⟨5877,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5877 : AnnotatedLeaf := [⟨⟨24030092736554011,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48027501301373924,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t5877 : CornerProof.Search := .done
def c5879 : Cut := ⟨5879,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f5879 : AnnotatedLeaf := [⟨⟨54898777279978000,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17158816757949935,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5879 : CornerProof.Search := .done
def c5892 : Cut := ⟨5892,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5892 : AnnotatedLeaf := [⟨⟨24030092736554011,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48027501301373924,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5892 : CornerProof.Search := .done
def c5893 : Cut := ⟨5893,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5893 : AnnotatedLeaf := [⟨⟨24030092736554011,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48027501301373924,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5893 : CornerProof.Search := .done
def cuts : List Cut := [c5591,c5634,c5655,c5662,c5692,c5709,c5743,c5748,c5749,c5767,c5768,c5861,c5864,c5865,c5877,c5879,c5892,c5893]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5591,t5591,c5591.box),(f5634,t5634,c5634.box),(f5655,t5655,c5655.box),(f5662,t5662,c5662.box),(f5692,t5692,c5692.box),(f5709,t5709,c5709.box),(f5743,t5743,c5743.box),(f5748,t5748,c5748.box),(f5749,t5749,c5749.box),(f5767,t5767,c5767.box),(f5768,t5768,c5768.box),(f5861,t5861,c5861.box),(f5864,t5864,c5864.box),(f5865,t5865,c5865.box),(f5877,t5877,c5877.box),(f5879,t5879,c5879.box),(f5892,t5892,c5892.box),(f5893,t5893,c5893.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5591 : FifthStrict.CornerKernel.rawCheck f5591 t5591 c5591.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5591 : StrictCut c5591 := physical c5591 f5591 t5591 check5591
theorem check5634 : FifthStrict.CornerKernel.rawCheck f5634 t5634 c5634.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5634 : StrictCut c5634 := physical c5634 f5634 t5634 check5634
theorem check5655 : FifthStrict.CornerKernel.rawCheck f5655 t5655 c5655.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5655 : StrictCut c5655 := physical c5655 f5655 t5655 check5655
theorem check5662 : FifthStrict.CornerKernel.rawCheck f5662 t5662 c5662.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5662 : StrictCut c5662 := physical c5662 f5662 t5662 check5662
theorem check5692 : FifthStrict.CornerKernel.rawCheck f5692 t5692 c5692.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5692 : StrictCut c5692 := physical c5692 f5692 t5692 check5692
theorem check5709 : FifthStrict.CornerKernel.rawCheck f5709 t5709 c5709.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5709 : StrictCut c5709 := physical c5709 f5709 t5709 check5709
theorem check5743 : FifthStrict.CornerKernel.rawCheck f5743 t5743 c5743.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5743 : StrictCut c5743 := physical c5743 f5743 t5743 check5743
theorem check5748 : FifthStrict.CornerKernel.rawCheck f5748 t5748 c5748.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5748 : StrictCut c5748 := physical c5748 f5748 t5748 check5748
theorem check5749 : FifthStrict.CornerKernel.rawCheck f5749 t5749 c5749.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5749 : StrictCut c5749 := physical c5749 f5749 t5749 check5749
theorem check5767 : FifthStrict.CornerKernel.rawCheck f5767 t5767 c5767.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5767 : StrictCut c5767 := physical c5767 f5767 t5767 check5767
theorem check5768 : FifthStrict.CornerKernel.rawCheck f5768 t5768 c5768.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5768 : StrictCut c5768 := physical c5768 f5768 t5768 check5768
theorem check5861 : FifthStrict.CornerKernel.rawCheck f5861 t5861 c5861.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5861 : StrictCut c5861 := physical c5861 f5861 t5861 check5861
theorem check5864 : FifthStrict.CornerKernel.rawCheck f5864 t5864 c5864.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5864 : StrictCut c5864 := physical c5864 f5864 t5864 check5864
theorem check5865 : FifthStrict.CornerKernel.rawCheck f5865 t5865 c5865.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5865 : StrictCut c5865 := physical c5865 f5865 t5865 check5865
theorem check5877 : FifthStrict.CornerKernel.rawCheck f5877 t5877 c5877.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5877 : StrictCut c5877 := physical c5877 f5877 t5877 check5877
theorem check5879 : FifthStrict.CornerKernel.rawCheck f5879 t5879 c5879.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5879 : StrictCut c5879 := physical c5879 f5879 t5879 check5879
theorem check5892 : FifthStrict.CornerKernel.rawCheck f5892 t5892 c5892.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5892 : StrictCut c5892 := physical c5892 f5892 t5892 check5892
theorem check5893 : FifthStrict.CornerKernel.rawCheck f5893 t5893 c5893.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5893 : StrictCut c5893 := physical c5893 f5893 t5893 check5893
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5591
  · exact area5634
  · exact area5655
  · exact area5662
  · exact area5692
  · exact area5709
  · exact area5743
  · exact area5748
  · exact area5749
  · exact area5767
  · exact area5768
  · exact area5861
  · exact area5864
  · exact area5865
  · exact area5877
  · exact area5879
  · exact area5892
  · exact area5893
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0044
