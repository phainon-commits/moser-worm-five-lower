import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0886
def c11039 : Cut := ⟨11039,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(1768559438007110,7074237752028440),(-7479166181771017,-7139204082599607),(-7534522176590841,-6458161865649292),(-9178976677628066,-8839014578456656),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f11039 : AnnotatedLeaf := [⟨⟨11902807358230494,[0, 6, 2, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨598116436614307,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17775709512895489,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26832213158494113,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1954454438163660,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12994293133529871,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t11039 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (2,0) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done) .done)
def c11127 : Cut := ⟨11127,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11127 : AnnotatedLeaf := [⟨⟨14634056941383899,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3176345654685582,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22966896051006500,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7289340304154078,[5, 10, 1, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43306469901606,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23947648616796268,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11127 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done))))
def c11130 : Cut := ⟨11130,[(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11130 : AnnotatedLeaf := [⟨⟨3973932428116956,[5, 10, 1, 4, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15146761494770534,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15458840052245038,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5230295058923446,[0, 9, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17897523902198632,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14350241101673327,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11130 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done))))
def c11145 : Cut := ⟨11145,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f11145 : AnnotatedLeaf := [⟨⟨16750887748596043,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨14586646632799998,[9, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨1201607288874559,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨9964510466419395,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12963711458305191,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨16590230442932746,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩]
def t11145 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)))
def c11194 : Cut := ⟨11194,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]⟩
def f11194 : AnnotatedLeaf := [⟨⟨11783759073468202,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10139051190908742,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16773122505081621,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13826540559436504,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1319605203192975,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18215515505839889,[0, 9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t11194 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) (.branch (1,0) (.branch (0,1) .done (.branch (2,0) .done .done)) .done) .done))
def c11274 : Cut := ⟨11274,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(0,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,-1359848396685640),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f11274 : AnnotatedLeaf := [⟨⟨7697569560751438,[2, 7, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5383611569412381,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16956301339864536,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29796409105430856,[2, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11015716562110724,[2, 10, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1207985900357998,[0, 2, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t11274 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))))
def c11284 : Cut := ⟨11284,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11284 : AnnotatedLeaf := [⟨⟨3546417893224067,[0, 2, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9204740032706794,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19817717550425097,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2119890029117912,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19544588860716666,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨17824239671737396,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t11284 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done .done))) .done))
def c11299 : Cut := ⟨11299,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11299 : AnnotatedLeaf := [⟨⟨16498671054119435,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨423988108298266,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨18973764093130919,[2, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24316857821530962,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4382058137951683,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7462254822896667,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11299 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,1) (.branch (1,1) .done .done) .done))) .done)
def cuts : List Cut := [c11039,c11127,c11130,c11145,c11194,c11274,c11284,c11299]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11039,t11039,c11039.box),(f11127,t11127,c11127.box),(f11130,t11130,c11130.box),(f11145,t11145,c11145.box),(f11194,t11194,c11194.box),(f11274,t11274,c11274.box),(f11284,t11284,c11284.box),(f11299,t11299,c11299.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11039 : FifthStrict.CornerKernel.rawCheck f11039 t11039 c11039.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11039 : StrictCut c11039 := physical c11039 f11039 t11039 check11039
theorem check11127 : FifthStrict.CornerKernel.rawCheck f11127 t11127 c11127.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11127 : StrictCut c11127 := physical c11127 f11127 t11127 check11127
theorem check11130 : FifthStrict.CornerKernel.rawCheck f11130 t11130 c11130.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11130 : StrictCut c11130 := physical c11130 f11130 t11130 check11130
theorem check11145 : FifthStrict.CornerKernel.rawCheck f11145 t11145 c11145.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11145 : StrictCut c11145 := physical c11145 f11145 t11145 check11145
theorem check11194 : FifthStrict.CornerKernel.rawCheck f11194 t11194 c11194.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11194 : StrictCut c11194 := physical c11194 f11194 t11194 check11194
theorem check11274 : FifthStrict.CornerKernel.rawCheck f11274 t11274 c11274.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11274 : StrictCut c11274 := physical c11274 f11274 t11274 check11274
theorem check11284 : FifthStrict.CornerKernel.rawCheck f11284 t11284 c11284.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11284 : StrictCut c11284 := physical c11284 f11284 t11284 check11284
theorem check11299 : FifthStrict.CornerKernel.rawCheck f11299 t11299 c11299.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11299 : StrictCut c11299 := physical c11299 f11299 t11299 check11299
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11039
  · exact area11127
  · exact area11130
  · exact area11145
  · exact area11194
  · exact area11274
  · exact area11284
  · exact area11299
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0886
