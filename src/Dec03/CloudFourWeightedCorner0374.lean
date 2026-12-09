import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0374
def c8263 : Cut := ⟨8263,[(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f8263 : AnnotatedLeaf := [⟨⟨544929285901148,[0, 9, 2, 3, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨22306464206470075,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5858528904312744,[0, 9, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18604565336747361,[0, 9, 8, 3, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24743106304496604,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t8263 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c8283 : Cut := ⟨8283,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(0,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8283 : AnnotatedLeaf := [⟨⟨13539273665374673,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4836252933785838,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2105481104383712,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17836732873276504,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33739853461107207,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8283 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c8284 : Cut := ⟨8284,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8284 : AnnotatedLeaf := [⟨⟨13539273665374673,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4836252933785838,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2105481104383712,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17836732873276504,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33739853461107207,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8284 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c8325 : Cut := ⟨8325,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8325 : AnnotatedLeaf := [⟨⟨25893835745035223,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3996335422333724,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1183860801701318,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9661996483654026,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31321565585203643,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t8325 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c8507 : Cut := ⟨8507,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f8507 : AnnotatedLeaf := [⟨⟨4601192847468396,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21299018625544897,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19227401852170437,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9408800870011525,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17521179842732679,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t8507 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done .done) .done)
def c8566 : Cut := ⟨8566,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-4079545190056918,-3399620991714099),(-8610882487532389,-4305441243766195),(-7479166181771017,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,0),(-2152720621883098,0)]⟩
def f8566 : AnnotatedLeaf := [⟨⟨6818906831919226,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25396729308253926,[0, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨33492615746947565,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨2732044153072097,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3617297997735119,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t8566 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
def c8708 : Cut := ⟨8708,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8708 : AnnotatedLeaf := [⟨⟨8082331684665610,[9, 8, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6366321874340888,[9, 8, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17922708841871131,[8, 10, 1, 6, 12, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨27541420266347691,[4, 0, 8, 5, 1, 11, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12144811370702613,[4, 8, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t8708 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c8722 : Cut := ⟨8722,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8722 : AnnotatedLeaf := [⟨⟨11129710534086932,[0, 9, 8, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18356883516499932,[4, 9, 8, 5, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨17288402125937197,[8, 2, 10, 1, 6, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3425421450871980,[4, 7, 8, 2, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21857176410531893,[4, 9, 8, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t8722 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c8263,c8283,c8284,c8325,c8507,c8566,c8708,c8722]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8263,t8263,c8263.box),(f8283,t8283,c8283.box),(f8284,t8284,c8284.box),(f8325,t8325,c8325.box),(f8507,t8507,c8507.box),(f8566,t8566,c8566.box),(f8708,t8708,c8708.box),(f8722,t8722,c8722.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8263 : FifthStrict.CornerKernel.rawCheck f8263 t8263 c8263.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8263 : StrictCut c8263 := physical c8263 f8263 t8263 check8263
theorem check8283 : FifthStrict.CornerKernel.rawCheck f8283 t8283 c8283.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8283 : StrictCut c8283 := physical c8283 f8283 t8283 check8283
theorem check8284 : FifthStrict.CornerKernel.rawCheck f8284 t8284 c8284.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8284 : StrictCut c8284 := physical c8284 f8284 t8284 check8284
theorem check8325 : FifthStrict.CornerKernel.rawCheck f8325 t8325 c8325.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8325 : StrictCut c8325 := physical c8325 f8325 t8325 check8325
theorem check8507 : FifthStrict.CornerKernel.rawCheck f8507 t8507 c8507.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8507 : StrictCut c8507 := physical c8507 f8507 t8507 check8507
theorem check8566 : FifthStrict.CornerKernel.rawCheck f8566 t8566 c8566.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8566 : StrictCut c8566 := physical c8566 f8566 t8566 check8566
theorem check8708 : FifthStrict.CornerKernel.rawCheck f8708 t8708 c8708.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8708 : StrictCut c8708 := physical c8708 f8708 t8708 check8708
theorem check8722 : FifthStrict.CornerKernel.rawCheck f8722 t8722 c8722.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8722 : StrictCut c8722 := physical c8722 f8722 t8722 check8722
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8263
  · exact area8283
  · exact area8284
  · exact area8325
  · exact area8507
  · exact area8566
  · exact area8708
  · exact area8722
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0374
