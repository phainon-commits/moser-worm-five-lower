import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0335
def c18541 : Cut := ⟨18541,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f18541 : AnnotatedLeaf := [⟨⟨2469074281885203,[0, 9, 6, 2, 3, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13828059879978734,[0, 6, 2, 10, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6020818164505652,[0, 9, 6, 2, 10, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨49739641711558345,[0, 9, 6, 7, 10, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t18541 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c18598 : Cut := ⟨18598,[(66026219018932111,75458536021636699),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-4266982664676271),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18598 : AnnotatedLeaf := [⟨⟨14983401452709404,[0, 2, 12, 1, 5, 10]⟩,.terminal⟩,⟨⟨11437517794487534,[0, 2, 1, 5, 10, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨30555047452248037,[0, 6, 7, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15081627338482958,[7, 1, 10, 11, 0, 6]⟩,(.rotate 1 .terminal)⟩]
def t18598 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c18624 : Cut := ⟨18624,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f18624 : AnnotatedLeaf := [⟨⟨17107381831152880,[0, 7, 12, 3, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28666675518412632,[0, 2, 12, 3, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13170223059404457,[7, 8, 3, 4, 11]⟩,.terminal⟩,⟨⟨13113313628957965,[11, 2, 12, 3, 5]⟩,.terminal⟩]
def t18624 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done .done) .done)
def c18628 : Cut := ⟨18628,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18628 : AnnotatedLeaf := [⟨⟨7094786385518742,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨17035399825531098,[0, 7, 12, 3, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2533435478830608,[0, 7, 8, 3, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨45393972348047486,[0, 7, 1, 5, 10]⟩,.terminal⟩]
def t18628 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c18748 : Cut := ⟨18748,[(68973818082277294,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-7265432098855454),(-10878787173485114,-8159090380113836),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f18748 : AnnotatedLeaf := [⟨⟨15349657881355612,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25479643074012879,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4499685314747167,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26728607767812277,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t18748 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c19134 : Cut := ⟨19134,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(1076360310941548,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19134 : AnnotatedLeaf := [⟨⟨9204241529066998,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10652954627892026,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8700955840473129,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43499442040495781,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t19134 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
def c19202 : Cut := ⟨19202,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19202 : AnnotatedLeaf := [⟨⟨25300210945889559,[0, 9, 7, 8, 1, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13819397201909148,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17520923173582716,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨15417062716546511,[0, 9, 7, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t19202 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c19239 : Cut := ⟨19239,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(0,1768559438007110),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-6458161865649292,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f19239 : AnnotatedLeaf := [⟨⟨18738547425661634,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23316646246586439,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20680225694068853,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9322174671611009,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t19239 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def cuts : List Cut := [c18541,c18598,c18624,c18628,c18748,c19134,c19202,c19239]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18541,t18541,c18541.box),(f18598,t18598,c18598.box),(f18624,t18624,c18624.box),(f18628,t18628,c18628.box),(f18748,t18748,c18748.box),(f19134,t19134,c19134.box),(f19202,t19202,c19202.box),(f19239,t19239,c19239.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18541 : FifthStrict.CornerKernel.rawCheck f18541 t18541 c18541.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18541 : StrictCut c18541 := physical c18541 f18541 t18541 check18541
theorem check18598 : FifthStrict.CornerKernel.rawCheck f18598 t18598 c18598.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18598 : StrictCut c18598 := physical c18598 f18598 t18598 check18598
theorem check18624 : FifthStrict.CornerKernel.rawCheck f18624 t18624 c18624.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18624 : StrictCut c18624 := physical c18624 f18624 t18624 check18624
theorem check18628 : FifthStrict.CornerKernel.rawCheck f18628 t18628 c18628.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18628 : StrictCut c18628 := physical c18628 f18628 t18628 check18628
theorem check18748 : FifthStrict.CornerKernel.rawCheck f18748 t18748 c18748.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18748 : StrictCut c18748 := physical c18748 f18748 t18748 check18748
theorem check19134 : FifthStrict.CornerKernel.rawCheck f19134 t19134 c19134.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19134 : StrictCut c19134 := physical c19134 f19134 t19134 check19134
theorem check19202 : FifthStrict.CornerKernel.rawCheck f19202 t19202 c19202.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19202 : StrictCut c19202 := physical c19202 f19202 t19202 check19202
theorem check19239 : FifthStrict.CornerKernel.rawCheck f19239 t19239 c19239.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19239 : StrictCut c19239 := physical c19239 f19239 t19239 check19239
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18541
  · exact area18598
  · exact area18624
  · exact area18628
  · exact area18748
  · exact area19134
  · exact area19202
  · exact area19239
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0335
