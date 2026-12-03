import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0189
def c5478 : Cut := ⟨5478,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(0,2152720621883097)]⟩
def f5478 : AnnotatedLeaf := [⟨⟨16339663162962672,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨6536698740964620,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29765529717962560,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4028803281199325,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨15365900398993601,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨20998735845155,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5478 : CornerProof.Search := (.branch (1,3) .done .done)
theorem check5478 : FifthStrict.CornerKernel.rawCheck f5478 t5478 c5478.box = true := by decide +kernel
theorem area5478 : StrictCut c5478 := physical c5478 f5478 t5478 check5478
def c5487 : Cut := ⟨5487,[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(-2039772595028460,-1699810495857050),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f5487 : AnnotatedLeaf := [⟨⟨1279355416430458,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7627883886536457,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10181836035887108,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20291081539770785,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11642189536074518,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21035247623228607,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t5487 : CornerProof.Search := (.branch (1,0) .done .done)
theorem check5487 : FifthStrict.CornerKernel.rawCheck f5487 t5487 c5487.box = true := by decide +kernel
theorem area5487 : StrictCut c5487 := physical c5487 f5487 t5487 check5487
def c5541 : Cut := ⟨5541,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5541 : AnnotatedLeaf := [⟨⟨19820606031319095,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1716228357575200,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3261453163972701,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13586048037518495,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25251897672929518,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8421360774612923,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5541 : CornerProof.Search := (.branch (2,0) .done .done)
theorem check5541 : FifthStrict.CornerKernel.rawCheck f5541 t5541 c5541.box = true := by decide +kernel
theorem area5541 : StrictCut c5541 := physical c5541 f5541 t5541 check5541
def c5546 : Cut := ⟨5546,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5546 : AnnotatedLeaf := [⟨⟨9075056683680043,[6, 2, 7, 1, 11, 5, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11356330359169812,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8577044097256989,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13080568280326527,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3617496728962178,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26351097888532384,[0, 6, 2, 7, 10, 1, 3, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5546 : CornerProof.Search := (.branch (1,0) .done .done)
theorem check5546 : FifthStrict.CornerKernel.rawCheck f5546 t5546 c5546.box = true := by decide +kernel
theorem area5546 : StrictCut c5546 := physical c5546 f5546 t5546 check5546
def c5827 : Cut := ⟨5827,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5827 : AnnotatedLeaf := [⟨⟨5153063158325906,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨450894198190140,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6514051111193446,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1890545480992511,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17351483577606496,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40697556511619435,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5827 : CornerProof.Search := (.branch (0,0) .done .done)
theorem check5827 : FifthStrict.CornerKernel.rawCheck f5827 t5827 c5827.box = true := by decide +kernel
theorem area5827 : StrictCut c5827 := physical c5827 f5827 t5827 check5827
def c5869 : Cut := ⟨5869,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5869 : AnnotatedLeaf := [⟨⟨2264282638930814,[2, 7, 10, 1, 11, 3, 4, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨2495635362035004,[0, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3771159187960089,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9643217049668643,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19684625733085163,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34198674066248220,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5869 : CornerProof.Search := (.branch (0,1) .done .done)
theorem check5869 : FifthStrict.CornerKernel.rawCheck f5869 t5869 c5869.box = true := by decide +kernel
theorem area5869 : StrictCut c5869 := physical c5869 f5869 t5869 check5869
def c6014 : Cut := ⟨6014,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f6014 : AnnotatedLeaf := [⟨⟨9717823330525516,[0, 9, 6, 7, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19423730784943441,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13947285754330889,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4802817062033551,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11288684286442759,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12877252819651778,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6014 : CornerProof.Search := (.branch (1,0) .done .done)
theorem check6014 : FifthStrict.CornerKernel.rawCheck f6014 t6014 c6014.box = true := by decide +kernel
theorem area6014 : StrictCut c6014 := physical c6014 f6014 t6014 check6014
def c6051 : Cut := ⟨6051,[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f6051 : AnnotatedLeaf := [⟨⟨17205037507979774,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6079936808668635,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1691006974708048,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4315502641306207,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39744258241061866,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3021851864203403,[0, 9, 6, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6051 : CornerProof.Search := (.branch (1,0) .done .done)
theorem check6051 : FifthStrict.CornerKernel.rawCheck f6051 t6051 c6051.box = true := by decide +kernel
theorem area6051 : StrictCut c6051 := physical c6051 f6051 t6051 check6051
def cuts : List Cut := [c5478,c5487,c5541,c5546,c5827,c5869,c6014,c6051]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5478
  · exact area5487
  · exact area5541
  · exact area5546
  · exact area5827
  · exact area5869
  · exact area6014
  · exact area6051
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0189
