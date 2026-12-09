import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0932
def c6244 : Cut := ⟨6244,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16927612185259088),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6244 : AnnotatedLeaf := [⟨⟨26368850141514756,[4, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7416629827849296,[5, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨24041242208079500,[5, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14230871860484382,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6244 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done))))
def c6249 : Cut := ⟨6249,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6249 : AnnotatedLeaf := [⟨⟨535851614319438,[2, 7, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25646766107749857,[5, 0, 2, 7, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨23608560495175745,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22266415820682894,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t6249 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (2,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done) .done))
def c6253 : Cut := ⟨6253,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6253 : AnnotatedLeaf := [⟨⟨26368850141514756,[4, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7416629827849296,[5, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨24041242208079500,[5, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14230871860484382,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6253 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (2,1) .done .done))))))
def c6850 : Cut := ⟨6850,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6850 : AnnotatedLeaf := [⟨⟨22099088431609224,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10192059567329210,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23670037296220332,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16096408742769168,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6850 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,1) (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done .done)) .done) .done)))
def c7634 : Cut := ⟨7634,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f7634 : AnnotatedLeaf := [⟨⟨6488418921443411,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3351655079623615,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6220924847358370,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨55996595189502539,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t7634 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (1,0) (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done)) .done)))
def c7786 : Cut := ⟨7786,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f7786 : AnnotatedLeaf := [⟨⟨14871367818708709,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9867979457279718,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27744122430175417,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19574124331764090,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t7786 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,0) (.branch (1,1) .done .done) .done) .done))) .done)
def c7945 : Cut := ⟨7945,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f7945 : AnnotatedLeaf := [⟨⟨11778141679609787,[0, 7, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1930262760244543,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24829700869613338,[0, 9, 6, 7, 8, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33519488728460266,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t7945 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))))
def c8279 : Cut := ⟨8279,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8279 : AnnotatedLeaf := [⟨⟨9810889090214596,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17096467771787113,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7133379135848763,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38016858040077461,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8279 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (2,3) .done (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done))) .done) .done)
def cuts : List Cut := [c6244,c6249,c6253,c6850,c7634,c7786,c7945,c8279]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6244,t6244,c6244.box),(f6249,t6249,c6249.box),(f6253,t6253,c6253.box),(f6850,t6850,c6850.box),(f7634,t7634,c7634.box),(f7786,t7786,c7786.box),(f7945,t7945,c7945.box),(f8279,t8279,c8279.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6244 : FifthStrict.CornerKernel.rawCheck f6244 t6244 c6244.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6244 : StrictCut c6244 := physical c6244 f6244 t6244 check6244
theorem check6249 : FifthStrict.CornerKernel.rawCheck f6249 t6249 c6249.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6249 : StrictCut c6249 := physical c6249 f6249 t6249 check6249
theorem check6253 : FifthStrict.CornerKernel.rawCheck f6253 t6253 c6253.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6253 : StrictCut c6253 := physical c6253 f6253 t6253 check6253
theorem check6850 : FifthStrict.CornerKernel.rawCheck f6850 t6850 c6850.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6850 : StrictCut c6850 := physical c6850 f6850 t6850 check6850
theorem check7634 : FifthStrict.CornerKernel.rawCheck f7634 t7634 c7634.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7634 : StrictCut c7634 := physical c7634 f7634 t7634 check7634
theorem check7786 : FifthStrict.CornerKernel.rawCheck f7786 t7786 c7786.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7786 : StrictCut c7786 := physical c7786 f7786 t7786 check7786
theorem check7945 : FifthStrict.CornerKernel.rawCheck f7945 t7945 c7945.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7945 : StrictCut c7945 := physical c7945 f7945 t7945 check7945
theorem check8279 : FifthStrict.CornerKernel.rawCheck f8279 t8279 c8279.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8279 : StrictCut c8279 := physical c8279 f8279 t8279 check8279
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6244
  · exact area6249
  · exact area6253
  · exact area6850
  · exact area7634
  · exact area7786
  · exact area7945
  · exact area8279
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0932
