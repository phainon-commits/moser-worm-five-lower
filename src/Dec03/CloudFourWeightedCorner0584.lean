import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0584
def c20661 : Cut := ⟨20661,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f20661 : AnnotatedLeaf := [⟨⟨13172056276654376,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7314679429155110,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12680112164628415,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21274567826563165,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17616178340926868,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t20661 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done))
def c20731 : Cut := ⟨20731,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f20731 : AnnotatedLeaf := [⟨⟨17733546848693302,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14734805650317120,[9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14044417950039267,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1603706536694832,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23941117052183412,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t20731 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c20819 : Cut := ⟨20819,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f20819 : AnnotatedLeaf := [⟨⟨27191596328307631,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5009045026676156,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1476863119960597,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18883164638995152,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19496924923988398,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20819 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (2,1) .done .done) .done))
def c21009 : Cut := ⟨21009,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(0,10878787173485113),(-4305441243766195,0),(-10878787173485114,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,4305441243766194)]⟩
def f21009 : AnnotatedLeaf := [⟨⟨30988542767446074,[0, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12279591989729203,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16202748818034551,[0, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11082794039651909,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1503916423066197,[0, 5, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t21009 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,0) .done .done) .done) .done)
def c21010 : Cut := ⟨21010,[(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21010 : AnnotatedLeaf := [⟨⟨1538640042422992,[0, 9, 2, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7105243895073928,[0, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18057744701175650,[0, 9, 8, 2, 1, 4, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7121897053591093,[0, 8, 2, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38234068345664271,[0, 8, 2, 1, 3, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t21010 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)
def c21110 : Cut := ⟨21110,[(70742377520284405,71921417145622478),(84890853024341283,88427971900355503),(3537118876014220,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f21110 : AnnotatedLeaf := [⟨⟨15397090513207018,[2, 10, 11, 7, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨18108330699399599,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15899467844273731,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15622817699944667,[0, 9, 8, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7029887281102918,[0, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t21110 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c21317 : Cut := ⟨21317,[(9432317002704587,14148475504056880),(127336279536511924,130873398412526144),(0,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f21317 : AnnotatedLeaf := [⟨⟨30084033188986332,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18741459633324,[0, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5261900672589986,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨25754656934496530,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨10938261782221762,[0, 8, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t21317 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c21484 : Cut := ⟨21484,[(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,0),(-6458161865649292,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f21484 : AnnotatedLeaf := [⟨⟨8916260697567681,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23597298325573181,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7379863305182572,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9742257186254826,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22421914523349673,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21484 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def cuts : List Cut := [c20661,c20731,c20819,c21009,c21010,c21110,c21317,c21484]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20661,t20661,c20661.box),(f20731,t20731,c20731.box),(f20819,t20819,c20819.box),(f21009,t21009,c21009.box),(f21010,t21010,c21010.box),(f21110,t21110,c21110.box),(f21317,t21317,c21317.box),(f21484,t21484,c21484.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20661 : FifthStrict.CornerKernel.rawCheck f20661 t20661 c20661.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20661 : StrictCut c20661 := physical c20661 f20661 t20661 check20661
theorem check20731 : FifthStrict.CornerKernel.rawCheck f20731 t20731 c20731.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20731 : StrictCut c20731 := physical c20731 f20731 t20731 check20731
theorem check20819 : FifthStrict.CornerKernel.rawCheck f20819 t20819 c20819.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20819 : StrictCut c20819 := physical c20819 f20819 t20819 check20819
theorem check21009 : FifthStrict.CornerKernel.rawCheck f21009 t21009 c21009.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21009 : StrictCut c21009 := physical c21009 f21009 t21009 check21009
theorem check21010 : FifthStrict.CornerKernel.rawCheck f21010 t21010 c21010.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21010 : StrictCut c21010 := physical c21010 f21010 t21010 check21010
theorem check21110 : FifthStrict.CornerKernel.rawCheck f21110 t21110 c21110.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21110 : StrictCut c21110 := physical c21110 f21110 t21110 check21110
theorem check21317 : FifthStrict.CornerKernel.rawCheck f21317 t21317 c21317.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21317 : StrictCut c21317 := physical c21317 f21317 t21317 check21317
theorem check21484 : FifthStrict.CornerKernel.rawCheck f21484 t21484 c21484.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21484 : StrictCut c21484 := physical c21484 f21484 t21484 check21484
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20661
  · exact area20731
  · exact area20819
  · exact area21009
  · exact area21010
  · exact area21110
  · exact area21317
  · exact area21484
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0584
