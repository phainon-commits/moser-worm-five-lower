import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0369
def c4555 : Cut := ⟨4555,[(70152857707615368,70742377520284405),(343984810692382908,344426950551884685),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7265432098855454,-6996342021120067),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4555 : AnnotatedLeaf := [⟨⟨2148725100351288,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16654434856674681,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20078040885097048,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28786889634891671,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4389503560913246,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4555 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c4822 : Cut := ⟨4822,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8191999443598927,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4822 : AnnotatedLeaf := [⟨⟨25267862994889241,[0, 9, 7, 2, 3, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨7127080149208344,[0, 7, 8, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14625338476908468,[0, 8, 10, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12332429733766988,[0, 8, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12704882683154893,[0, 9, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t4822 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c4835 : Cut := ⟨4835,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4835 : AnnotatedLeaf := [⟨⟨25267862994889241,[0, 9, 7, 2, 3, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨7127080149208344,[0, 7, 8, 10, 3, 1, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14625338476908468,[0, 8, 10, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12332429733766988,[0, 8, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12704882683154893,[0, 9, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t4835 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c4927 : Cut := ⟨4927,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-6458161865649292,-4305441243766195),(-8499052479285246,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4927 : AnnotatedLeaf := [⟨⟨12885867232970032,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2722075561387733,[6, 2, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨18217477940573395,[6, 2, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨25844256687416872,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12387916615579900,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4927 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c5185 : Cut := ⟨5185,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5185 : AnnotatedLeaf := [⟨⟨13643894734676687,[0, 9, 7, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9715242361904442,[0, 9, 7, 10, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14607730987632518,[0, 9, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28796696096979481,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5294029856734805,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t5185 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c5274 : Cut := ⟨5274,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-9000410708806678),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5274 : AnnotatedLeaf := [⟨⟨11654954046110133,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4306446307394281,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32908797121075516,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18716761407281780,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨4470635156066224,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t5274 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done .done))
def c5343 : Cut := ⟨5343,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5343 : AnnotatedLeaf := [⟨⟨3001201169580301,[9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6805952238786586,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨32614306852648151,[0, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨6734067655031943,[12, 0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨22902066121880952,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩]
def t5343 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c5646 : Cut := ⟨5646,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5646 : AnnotatedLeaf := [⟨⟨21803408453155495,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4687105891860719,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10177952996259593,[6, 2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨11605183638080400,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23783943058571727,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5646 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c4555,c4822,c4835,c4927,c5185,c5274,c5343,c5646]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4555,t4555,c4555.box),(f4822,t4822,c4822.box),(f4835,t4835,c4835.box),(f4927,t4927,c4927.box),(f5185,t5185,c5185.box),(f5274,t5274,c5274.box),(f5343,t5343,c5343.box),(f5646,t5646,c5646.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4555 : FifthStrict.CornerKernel.rawCheck f4555 t4555 c4555.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4555 : StrictCut c4555 := physical c4555 f4555 t4555 check4555
theorem check4822 : FifthStrict.CornerKernel.rawCheck f4822 t4822 c4822.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4822 : StrictCut c4822 := physical c4822 f4822 t4822 check4822
theorem check4835 : FifthStrict.CornerKernel.rawCheck f4835 t4835 c4835.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4835 : StrictCut c4835 := physical c4835 f4835 t4835 check4835
theorem check4927 : FifthStrict.CornerKernel.rawCheck f4927 t4927 c4927.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4927 : StrictCut c4927 := physical c4927 f4927 t4927 check4927
theorem check5185 : FifthStrict.CornerKernel.rawCheck f5185 t5185 c5185.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5185 : StrictCut c5185 := physical c5185 f5185 t5185 check5185
theorem check5274 : FifthStrict.CornerKernel.rawCheck f5274 t5274 c5274.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5274 : StrictCut c5274 := physical c5274 f5274 t5274 check5274
theorem check5343 : FifthStrict.CornerKernel.rawCheck f5343 t5343 c5343.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5343 : StrictCut c5343 := physical c5343 f5343 t5343 check5343
theorem check5646 : FifthStrict.CornerKernel.rawCheck f5646 t5646 c5646.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5646 : StrictCut c5646 := physical c5646 f5646 t5646 check5646
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4555
  · exact area4822
  · exact area4835
  · exact area4927
  · exact area5185
  · exact area5274
  · exact area5343
  · exact area5646
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0369
