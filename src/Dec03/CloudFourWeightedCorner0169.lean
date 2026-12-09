import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0169
def c26834 : Cut := ⟨26834,[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,10611356628042660),(13598483966856391,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f26834 : AnnotatedLeaf := [⟨⟨17519887922129173,[0, 9, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13944247431930994,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14499001338433650,[7, 10, 1, 3, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨4666127332162893,[7, 10, 11, 5, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨21428330013271224,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t26834 : CornerProof.Search := (.branch (0,0) .done .done)
def c26882 : Cut := ⟨26882,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-12916323731298583,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f26882 : AnnotatedLeaf := [⟨⟨20245002458010789,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨208660129625643,[0, 9, 2, 3, 5]⟩,.terminal⟩,⟨⟨31358928992280712,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7416309467202513,[0, 9, 6, 2, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12828692990808276,[0, 9, 6, 2, 10, 3, 5]⟩,(.rotate 6 .terminal)⟩]
def t26882 : CornerProof.Search := (.branch (2,3) .done .done)
def c26896 : Cut := ⟨26896,[(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26896 : AnnotatedLeaf := [⟨⟨743907901098384,[0, 6, 2, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8702149843507293,[0, 9, 6, 2, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5521845704893237,[2, 7, 10, 1, 5, 0, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39882640134354758,[2, 7, 1, 5, 0, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17207050454074261,[2, 7, 8, 3, 5, 0, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t26896 : CornerProof.Search := (.branch (1,3) .done .done)
def c26906 : Cut := ⟨26906,[(61310060517579817,62489100142917890),(328952055469322472,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f26906 : AnnotatedLeaf := [⟨⟨2067059707012312,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32657737261611502,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21241512990565334,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10005326779950750,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6085957298788035,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t26906 : CornerProof.Search := (.branch (1,3) .done .done)
def c26913 : Cut := ⟨26913,[(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f26913 : AnnotatedLeaf := [⟨⟨19688828204027049,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22785537391048982,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨7967809749745265,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2302730409381631,[2, 7, 10, 1, 11, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨19312688283725006,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26913 : CornerProof.Search := (.branch (1,3) .done .done)
def c26945 : Cut := ⟨26945,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f26945 : AnnotatedLeaf := [⟨⟨23336295032107594,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13478736986280763,[0, 6, 2, 7, 3, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14764015895943830,[0, 9, 2, 3, 5]⟩,.terminal⟩,⟨⟨3418467597973054,[0, 6, 2, 7, 3, 1, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17060078525622693,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26945 : CornerProof.Search := (.branch (0,3) .done .done)
def c26990 : Cut := ⟨26990,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26990 : AnnotatedLeaf := [⟨⟨15122837725031596,[9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14267156966365339,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21565911667238067,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4600573656562828,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16501114022730103,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t26990 : CornerProof.Search := (.branch (0,0) .done .done)
def c27055 : Cut := ⟨27055,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27055 : AnnotatedLeaf := [⟨⟨11205477137533064,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1634995095343899,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14737451446320199,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨704848866077343,[2, 7, 10, 1, 11, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨43774821492653429,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t27055 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c26834,c26882,c26896,c26906,c26913,c26945,c26990,c27055]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26834,t26834,c26834.box),(f26882,t26882,c26882.box),(f26896,t26896,c26896.box),(f26906,t26906,c26906.box),(f26913,t26913,c26913.box),(f26945,t26945,c26945.box),(f26990,t26990,c26990.box),(f27055,t27055,c27055.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26834 : FifthStrict.CornerKernel.rawCheck f26834 t26834 c26834.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26834 : StrictCut c26834 := physical c26834 f26834 t26834 check26834
theorem check26882 : FifthStrict.CornerKernel.rawCheck f26882 t26882 c26882.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26882 : StrictCut c26882 := physical c26882 f26882 t26882 check26882
theorem check26896 : FifthStrict.CornerKernel.rawCheck f26896 t26896 c26896.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26896 : StrictCut c26896 := physical c26896 f26896 t26896 check26896
theorem check26906 : FifthStrict.CornerKernel.rawCheck f26906 t26906 c26906.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26906 : StrictCut c26906 := physical c26906 f26906 t26906 check26906
theorem check26913 : FifthStrict.CornerKernel.rawCheck f26913 t26913 c26913.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26913 : StrictCut c26913 := physical c26913 f26913 t26913 check26913
theorem check26945 : FifthStrict.CornerKernel.rawCheck f26945 t26945 c26945.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26945 : StrictCut c26945 := physical c26945 f26945 t26945 check26945
theorem check26990 : FifthStrict.CornerKernel.rawCheck f26990 t26990 c26990.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26990 : StrictCut c26990 := physical c26990 f26990 t26990 check26990
theorem check27055 : FifthStrict.CornerKernel.rawCheck f27055 t27055 c27055.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27055 : StrictCut c27055 := physical c27055 f27055 t27055 check27055
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26834
  · exact area26882
  · exact area26896
  · exact area26906
  · exact area26913
  · exact area26945
  · exact area26990
  · exact area27055
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0169
