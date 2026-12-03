import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0431
def c7473 : Cut := ⟨7473,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f7473 : AnnotatedLeaf := [⟨⟨11922776847206998,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12828940652759232,[0, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨1754817436438971,[6, 2, 7, 1, 3, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19750005697576008,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8762999752246749,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15265176780737187,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1772876870962786,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t7473 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done .done))
theorem check7473 : FifthStrict.CornerKernel.rawCheck f7473 t7473 c7473.box = true := by decide +kernel
theorem area7473 : StrictCut c7473 := physical c7473 f7473 t7473 check7473
def c7618 : Cut := ⟨7618,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7618 : AnnotatedLeaf := [⟨⟨13720226785192945,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨493483478407393,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6468841593719246,[9, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨19317219985814051,[6, 2, 7, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨4517598400279432,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24010306009461572,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨3529917785053292,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7618 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
theorem check7618 : FifthStrict.CornerKernel.rawCheck f7618 t7618 c7618.box = true := by decide +kernel
theorem area7618 : StrictCut c7618 := physical c7618 f7618 t7618 check7618
def c7833 : Cut := ⟨7833,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f7833 : AnnotatedLeaf := [⟨⟨10624493834455038,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7587436517851087,[0, 9, 8, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3449424408481344,[8, 10, 1, 6, 12, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨13361408069345739,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨8597194210796161,[0, 9, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15647645648373593,[0, 9, 7, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12789991348624970,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t7833 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
theorem check7833 : FifthStrict.CornerKernel.rawCheck f7833 t7833 c7833.box = true := by decide +kernel
theorem area7833 : StrictCut c7833 := physical c7833 f7833 t7833 check7833
def c8700 : Cut := ⟨8700,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f8700 : AnnotatedLeaf := [⟨⟨147691694550642,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨11746459745204702,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7862977111484178,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1210371581971034,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9008686946818812,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22920936037283510,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19160470920615055,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8700 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
theorem check8700 : FifthStrict.CornerKernel.rawCheck f8700 t8700 c8700.box = true := by decide +kernel
theorem area8700 : StrictCut c8700 := physical c8700 f8700 t8700 check8700
def c9153 : Cut := ⟨9153,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9153 : AnnotatedLeaf := [⟨⟨1542956506940006,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1306991016953478,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18343856205716931,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18872516255978603,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8578710717349492,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19416101235405380,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3996462099584043,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t9153 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
theorem check9153 : FifthStrict.CornerKernel.rawCheck f9153 t9153 c9153.box = true := by decide +kernel
theorem area9153 : StrictCut c9153 := physical c9153 f9153 t9153 check9153
def c10180 : Cut := ⟨10180,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10180 : AnnotatedLeaf := [⟨⟨5449061559583686,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9338636454480392,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9775802960416640,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨9893301874812235,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5370927420620000,[0, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6889627397370501,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25340236370644479,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10180 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
theorem check10180 : FifthStrict.CornerKernel.rawCheck f10180 t10180 c10180.box = true := by decide +kernel
theorem area10180 : StrictCut c10180 := physical c10180 f10180 t10180 check10180
def c10190 : Cut := ⟨10190,[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-636396817872291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10190 : AnnotatedLeaf := [⟨⟨1983394503232792,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨91046715804054,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10822706066727498,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8777227172693023,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9871655711355657,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22908064385939986,[0, 6, 2, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17603499482174923,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10190 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
theorem check10190 : FifthStrict.CornerKernel.rawCheck f10190 t10190 c10190.box = true := by decide +kernel
theorem area10190 : StrictCut c10190 := physical c10190 f10190 t10190 check10190
def c11306 : Cut := ⟨11306,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11306 : AnnotatedLeaf := [⟨⟨31714168792245908,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4584953371615257,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7434822640961616,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6465427432856135,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5154832095048880,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4851809231589904,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11851580473610234,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11306 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
theorem check11306 : FifthStrict.CornerKernel.rawCheck f11306 t11306 c11306.box = true := by decide +kernel
theorem area11306 : StrictCut c11306 := physical c11306 f11306 t11306 check11306
def cuts : List Cut := [c7473,c7618,c7833,c8700,c9153,c10180,c10190,c11306]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7473
  · exact area7618
  · exact area7833
  · exact area8700
  · exact area9153
  · exact area10180
  · exact area10190
  · exact area11306
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0431
