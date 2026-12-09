import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0969
def c28194 : Cut := ⟨28194,[(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-5919981710178518),(407917319272769,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-2152720621883098,0)]⟩
def f28194 : AnnotatedLeaf := [⟨⟨2203284951032270,[2, 10, 11, 5, 12, 0, 7]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1235621502116640,[2, 1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19716545969923819,[2, 7, 1, 5, 12, 0, 9]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2480020700059788,[2, 7, 10, 11, 5, 12, 0]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨27417894310665549,[2, 10, 11, 4, 12, 0, 9, 7]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨19004226604129868,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t28194 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) (.branch (1,1) (.branch (0,3) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done) .done))
def c28966 : Cut := ⟨28966,[(70742377520284405,75458536021636699),(83122293586334172,84890853024341283),(0,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,16318180760227669),(-13992684042240132,-12916323731298583),(0,8159090380113834),(-4305441243766195,0)]⟩
def f28966 : AnnotatedLeaf := [⟨⟨11557950173418914,[0, 9, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6167736182837620,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1915645372890791,[0, 2, 5, 11, 7, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14243393813003511,[0, 5, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19823976473043231,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨18348892022733866,[5, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t28966 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (0,1) (.branch (0,0) .done (.branch (2,2) (.branch (2,0) .done .done) .done)) .done)) .done)
def c29483 : Cut := ⟨29483,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]⟩
def f29483 : AnnotatedLeaf := [⟨⟨661195942602406,[2, 1, 11, 5, 0, 9]⟩,.terminal⟩,⟨⟨14943014381287230,[4, 0, 9, 2, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨15457558852765485,[5, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨18544886642359510,[9, 2, 7, 1, 3, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13287019398853664,[4, 0, 6, 2, 1, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9163918820059637,[9, 2, 7, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29483 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,0) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done) .done) .done)
def c29692 : Cut := ⟨29692,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f29692 : AnnotatedLeaf := [⟨⟨3869283036311202,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19078889330339527,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11511509763125900,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1221618619467603,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34682439894898813,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1693853393784888,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29692 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (1,3) .done .done) (.branch (1,3) .done (.branch (2,1) .done .done))) .done))
def c30273 : Cut := ⟨30273,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30273 : AnnotatedLeaf := [⟨⟨4382095756397867,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4777275671340514,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3653498219806500,[6, 2, 7, 10, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨7393084079641765,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18084396499393922,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33767243811347366,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30273 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (2,2) (.branch (1,0) .done .done) .done)))))
def c31128 : Cut := ⟨31128,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4224429773093114,0),(-10878787173485114,0),(0,4305441243766194)]⟩
def f31128 : AnnotatedLeaf := [⟨⟨14997774003356390,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17221528211032296,[4, 9, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8061484774171244,[4, 0, 2, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6467639103057580,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16956183254424091,[4, 0, 6, 2, 10, 1, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8352984691886333,[4, 9, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t31128 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (1,1) (.branch (2,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done)))
def c31177 : Cut := ⟨31177,[(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,2719696793371278),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f31177 : AnnotatedLeaf := [⟨⟨9925974085018396,[4, 0, 7, 1, 11]⟩,.terminal⟩,⟨⟨12028140326005748,[0, 2, 10, 1, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16316465373460468,[9, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨20819385213991730,[4, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨8560660226546057,[4, 0, 2, 8, 1]⟩,.terminal⟩,⟨⟨4406968812905534,[4, 0, 7, 1]⟩,.terminal⟩]
def t31177 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done .done) (.branch (0,0) .done .done)))))
def c31212 : Cut := ⟨31212,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f31212 : AnnotatedLeaf := [⟨⟨918027223731314,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4696307002797323,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29645723951749128,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14678800686734987,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2564968821295297,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19553766351619885,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31212 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (2,3) (.branch (0,1) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done) .done) .done)
def cuts : List Cut := [c28194,c28966,c29483,c29692,c30273,c31128,c31177,c31212]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28194,t28194,c28194.box),(f28966,t28966,c28966.box),(f29483,t29483,c29483.box),(f29692,t29692,c29692.box),(f30273,t30273,c30273.box),(f31128,t31128,c31128.box),(f31177,t31177,c31177.box),(f31212,t31212,c31212.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28194 : FifthStrict.CornerKernel.rawCheck f28194 t28194 c28194.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28194 : StrictCut c28194 := physical c28194 f28194 t28194 check28194
theorem check28966 : FifthStrict.CornerKernel.rawCheck f28966 t28966 c28966.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28966 : StrictCut c28966 := physical c28966 f28966 t28966 check28966
theorem check29483 : FifthStrict.CornerKernel.rawCheck f29483 t29483 c29483.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29483 : StrictCut c29483 := physical c29483 f29483 t29483 check29483
theorem check29692 : FifthStrict.CornerKernel.rawCheck f29692 t29692 c29692.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29692 : StrictCut c29692 := physical c29692 f29692 t29692 check29692
theorem check30273 : FifthStrict.CornerKernel.rawCheck f30273 t30273 c30273.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30273 : StrictCut c30273 := physical c30273 f30273 t30273 check30273
theorem check31128 : FifthStrict.CornerKernel.rawCheck f31128 t31128 c31128.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31128 : StrictCut c31128 := physical c31128 f31128 t31128 check31128
theorem check31177 : FifthStrict.CornerKernel.rawCheck f31177 t31177 c31177.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31177 : StrictCut c31177 := physical c31177 f31177 t31177 check31177
theorem check31212 : FifthStrict.CornerKernel.rawCheck f31212 t31212 c31212.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31212 : StrictCut c31212 := physical c31212 f31212 t31212 check31212
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28194
  · exact area28966
  · exact area29483
  · exact area29692
  · exact area30273
  · exact area31128
  · exact area31177
  · exact area31212
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0969
