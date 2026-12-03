import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0635
def c12837 : Cut := ⟨12837,[(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12837 : AnnotatedLeaf := [⟨⟨3782222770615707,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨1612263664225770,[6, 2, 10, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨22317356814990176,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1122939205541732,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5753879594187747,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨17273741215781985,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨20195190772584815,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t12837 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
theorem check12837 : FifthStrict.CornerKernel.rawCheck f12837 t12837 c12837.box = true := by decide +kernel
theorem area12837 : StrictCut c12837 := physical c12837 f12837 t12837 check12837
def c13461 : Cut := ⟨13461,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-6458161865649292,-80055986976137)]⟩
def f13461 : AnnotatedLeaf := [⟨⟨4393604646820321,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9867569449569642,[2, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14248247684595500,[4, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9136745910511853,[4, 0, 6, 2, 1, 3]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20847848086932514,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6762325761109857,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6801252498388245,[0, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t13461 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
theorem check13461 : FifthStrict.CornerKernel.rawCheck f13461 t13461 c13461.box = true := by decide +kernel
theorem area13461 : StrictCut c13461 := physical c13461 f13461 t13461 check13461
def c15672 : Cut := ⟨15672,[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(-13598483966856393,-12238635570170754),(4305441243766194,6458161865649291),(-16318180760227671,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f15672 : AnnotatedLeaf := [⟨⟨3558603196222454,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2094250642216775,[4, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12483647651370810,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22791764847290287,[0, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8666782471810786,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12649240109918421,[9, 8, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9813305119098399,[9, 8, 5, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t15672 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)
theorem check15672 : FifthStrict.CornerKernel.rawCheck f15672 t15672 c15672.box = true := by decide +kernel
theorem area15672 : StrictCut c15672 := physical c15672 f15672 t15672 check15672
def c15773 : Cut := ⟨15773,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f15773 : AnnotatedLeaf := [⟨⟨25222754148387964,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3494661013096851,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3179355356273358,[0, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3465564733085088,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11257536443382458,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8903641971699760,[0, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16534080372002455,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t15773 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done))
theorem check15773 : FifthStrict.CornerKernel.rawCheck f15773 t15773 c15773.box = true := by decide +kernel
theorem area15773 : StrictCut c15773 := physical c15773 f15773 t15773 check15773
def c15901 : Cut := ⟨15901,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]⟩
def f15901 : AnnotatedLeaf := [⟨⟨6360726949724764,[2, 7, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨402265409424545,[0, 9, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18999099596253149,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2592409861157036,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5702431181164296,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16106415292689206,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21894245747514936,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t15901 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)
theorem check15901 : FifthStrict.CornerKernel.rawCheck f15901 t15901 c15901.box = true := by decide +kernel
theorem area15901 : StrictCut c15901 := physical c15901 f15901 t15901 check15901
def c16187 : Cut := ⟨16187,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f16187 : AnnotatedLeaf := [⟨⟨1718353121566825,[2, 10, 1, 4, 9, 6]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1248723661147341,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨208273108079405,[0, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨256751800023460,[2, 7, 1, 8, 4, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43709774958400203,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨20613884428965954,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨4301832959744744,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩]
def t16187 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)
theorem check16187 : FifthStrict.CornerKernel.rawCheck f16187 t16187 c16187.box = true := by decide +kernel
theorem area16187 : StrictCut c16187 := physical c16187 f16187 t16187 check16187
def c16552 : Cut := ⟨16552,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16552 : AnnotatedLeaf := [⟨⟨15649866303656788,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3476346563289,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4733385381301351,[4, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5996411464795878,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21337595718039416,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14280306742421014,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10056552081150196,[0, 9, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16552 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
theorem check16552 : FifthStrict.CornerKernel.rawCheck f16552 t16552 c16552.box = true := by decide +kernel
theorem area16552 : StrictCut c16552 := physical c16552 f16552 t16552 check16552
def c16553 : Cut := ⟨16553,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16553 : AnnotatedLeaf := [⟨⟨15649866303656788,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3476346563289,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4733385381301351,[4, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5996411464795878,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21337595718039416,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14280306742421014,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10056552081150196,[0, 9, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16553 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
theorem check16553 : FifthStrict.CornerKernel.rawCheck f16553 t16553 c16553.box = true := by decide +kernel
theorem area16553 : StrictCut c16553 := physical c16553 f16553 t16553 check16553
def cuts : List Cut := [c12837,c13461,c15672,c15773,c15901,c16187,c16552,c16553]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12837
  · exact area13461
  · exact area15672
  · exact area15773
  · exact area15901
  · exact area16187
  · exact area16552
  · exact area16553
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0635
