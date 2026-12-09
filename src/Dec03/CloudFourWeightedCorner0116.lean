import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0116
def c21576 : Cut := ⟨21576,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(0,2152720621883097)]⟩
def f21576 : AnnotatedLeaf := [⟨⟨30677026073709310,[2, 7, 1, 5, 12, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26907015335912986,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1570336088401745,[2, 7, 1, 11, 8, 4, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨12903216539903894,[2, 7, 1, 3, 4, 9, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t21576 : CornerProof.Search := (.branch (0,0) .done .done)
def c21636 : Cut := ⟨21636,[(64847179393594037,65436699206263074),(337352712799856244,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21636 : AnnotatedLeaf := [⟨⟨24424693380103008,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3538601878056367,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3753228448317285,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨40341070331451274,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21636 : CornerProof.Search := (.branch (1,1) .done .done)
def c21687 : Cut := ⟨21687,[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]⟩
def f21687 : AnnotatedLeaf := [⟨⟨8327140218625328,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5460845997178776,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9694340759717048,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨48575267062406781,[2, 7, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t21687 : CornerProof.Search := (.branch (2,3) .done .done)
def c21797 : Cut := ⟨21797,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8550491017969201,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]⟩
def f21797 : AnnotatedLeaf := [⟨⟨16841373961786245,[9, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9327084397165461,[9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20021401474476817,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25867734204499411,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t21797 : CornerProof.Search := (.branch (2,1) .done .done)
def c25456 : Cut := ⟨25456,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3721413381703116,3762589149724788),(-13935491528299065,-13811964224234046),(-7534522176590841,-7334798065236749),(-16318180760227671,-14361341137461124),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25456 : AnnotatedLeaf := [⟨⟨9467880603132846,[4, 0, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨15303214239982376,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨15150219322535632,[4, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32136279872277080,[4, 0, 6, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩]
def t25456 : CornerProof.Search := (.branch (1,0) .done .done)
def c25789 : Cut := ⟨25789,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def f25789 : AnnotatedLeaf := [⟨⟨21484918499193872,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34985202953356128,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6983780148693839,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8603692436684095,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t25789 : CornerProof.Search := (.branch (1,1) .done .done)
def c25800 : Cut := ⟨25800,[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f25800 : AnnotatedLeaf := [⟨⟨30186095997527218,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12303794550299474,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11157426107409624,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18410277382691619,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t25800 : CornerProof.Search := (.branch (2,3) .done .done)
def c25822 : Cut := ⟨25822,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f25822 : AnnotatedLeaf := [⟨⟨39535121025536543,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1483343765278930,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10836874020058698,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20202255227053764,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t25822 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c21576,c21636,c21687,c21797,c25456,c25789,c25800,c25822]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21576,t21576,c21576.box),(f21636,t21636,c21636.box),(f21687,t21687,c21687.box),(f21797,t21797,c21797.box),(f25456,t25456,c25456.box),(f25789,t25789,c25789.box),(f25800,t25800,c25800.box),(f25822,t25822,c25822.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21576 : FifthStrict.CornerKernel.rawCheck f21576 t21576 c21576.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21576 : StrictCut c21576 := physical c21576 f21576 t21576 check21576
theorem check21636 : FifthStrict.CornerKernel.rawCheck f21636 t21636 c21636.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21636 : StrictCut c21636 := physical c21636 f21636 t21636 check21636
theorem check21687 : FifthStrict.CornerKernel.rawCheck f21687 t21687 c21687.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21687 : StrictCut c21687 := physical c21687 f21687 t21687 check21687
theorem check21797 : FifthStrict.CornerKernel.rawCheck f21797 t21797 c21797.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21797 : StrictCut c21797 := physical c21797 f21797 t21797 check21797
theorem check25456 : FifthStrict.CornerKernel.rawCheck f25456 t25456 c25456.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25456 : StrictCut c25456 := physical c25456 f25456 t25456 check25456
theorem check25789 : FifthStrict.CornerKernel.rawCheck f25789 t25789 c25789.box = true := check_of_batch batchCheckOK 5 rfl
theorem area25789 : StrictCut c25789 := physical c25789 f25789 t25789 check25789
theorem check25800 : FifthStrict.CornerKernel.rawCheck f25800 t25800 c25800.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25800 : StrictCut c25800 := physical c25800 f25800 t25800 check25800
theorem check25822 : FifthStrict.CornerKernel.rawCheck f25822 t25822 c25822.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25822 : StrictCut c25822 := physical c25822 f25822 t25822 check25822
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21576
  · exact area21636
  · exact area21687
  · exact area21797
  · exact area25456
  · exact area25789
  · exact area25800
  · exact area25822
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0116
