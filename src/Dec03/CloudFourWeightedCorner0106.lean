import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0106
def c16373 : Cut := ⟨16373,[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-10600950384697433,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16373 : AnnotatedLeaf := [⟨⟨28257948704128440,[0, 6, 2, 7, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14214170351338271,[2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20423078009623748,[2, 7, 10, 11, 1, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨9162396972837475,[0, 9, 2, 7, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t16373 : CornerProof.Search := (.branch (0,3) .done .done)
def c16386 : Cut := ⟨16386,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16386 : AnnotatedLeaf := [⟨⟨11404820652386508,[0, 6, 2, 7, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18520384845146086,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨14155867759368649,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27976520781026691,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t16386 : CornerProof.Search := (.branch (1,3) .done .done)
def c16713 : Cut := ⟨16713,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f16713 : AnnotatedLeaf := [⟨⟨35301748433142637,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4955348284059844,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23483974500351237,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8316522820374216,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t16713 : CornerProof.Search := (.branch (1,3) .done .done)
def c16721 : Cut := ⟨16721,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def f16721 : AnnotatedLeaf := [⟨⟨23882454652705641,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13868882970787477,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11197571770948757,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23108684643486059,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16721 : CornerProof.Search := (.branch (1,0) .done .done)
def c16740 : Cut := ⟨16740,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f16740 : AnnotatedLeaf := [⟨⟨2527047359473411,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.rotate 7 .terminal)⟩,⟨⟨13556251384834983,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨38552096626938922,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17422198666680618,[4, 0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t16740 : CornerProof.Search := (.branch (0,1) .done .done)
def c16924 : Cut := ⟨16924,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16924 : AnnotatedLeaf := [⟨⟨5764659980962694,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨9663108836733189,[6, 2, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24408945192926019,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32220880027306032,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t16924 : CornerProof.Search := (.branch (0,0) .done .done)
def c16965 : Cut := ⟨16965,[(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16965 : AnnotatedLeaf := [⟨⟨17532279504928408,[0, 8, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨21399996945895514,[2, 10, 1, 3, 4, 0, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23115656913169512,[2, 1, 4, 12, 9]⟩,.terminal⟩,⟨⟨10009660673934500,[0, 8, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t16965 : CornerProof.Search := (.branch (1,0) .done .done)
def c17032 : Cut := ⟨17032,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]⟩
def f17032 : AnnotatedLeaf := [⟨⟨29189721561522808,[0, 5, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3120505342761830,[0, 5, 3, 7, 10]⟩,.terminal⟩,⟨⟨2231186009528441,[0, 8, 5, 1, 7, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨37516181124114855,[0, 11, 5, 12, 1, 7, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩]
def t17032 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c16373,c16386,c16713,c16721,c16740,c16924,c16965,c17032]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16373,t16373,c16373.box),(f16386,t16386,c16386.box),(f16713,t16713,c16713.box),(f16721,t16721,c16721.box),(f16740,t16740,c16740.box),(f16924,t16924,c16924.box),(f16965,t16965,c16965.box),(f17032,t17032,c17032.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16373 : FifthStrict.CornerKernel.rawCheck f16373 t16373 c16373.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16373 : StrictCut c16373 := physical c16373 f16373 t16373 check16373
theorem check16386 : FifthStrict.CornerKernel.rawCheck f16386 t16386 c16386.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16386 : StrictCut c16386 := physical c16386 f16386 t16386 check16386
theorem check16713 : FifthStrict.CornerKernel.rawCheck f16713 t16713 c16713.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16713 : StrictCut c16713 := physical c16713 f16713 t16713 check16713
theorem check16721 : FifthStrict.CornerKernel.rawCheck f16721 t16721 c16721.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16721 : StrictCut c16721 := physical c16721 f16721 t16721 check16721
theorem check16740 : FifthStrict.CornerKernel.rawCheck f16740 t16740 c16740.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16740 : StrictCut c16740 := physical c16740 f16740 t16740 check16740
theorem check16924 : FifthStrict.CornerKernel.rawCheck f16924 t16924 c16924.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16924 : StrictCut c16924 := physical c16924 f16924 t16924 check16924
theorem check16965 : FifthStrict.CornerKernel.rawCheck f16965 t16965 c16965.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16965 : StrictCut c16965 := physical c16965 f16965 t16965 check16965
theorem check17032 : FifthStrict.CornerKernel.rawCheck f17032 t17032 c17032.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17032 : StrictCut c17032 := physical c17032 f17032 t17032 check17032
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16373
  · exact area16386
  · exact area16713
  · exact area16721
  · exact area16740
  · exact area16924
  · exact area16965
  · exact area17032
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0106
