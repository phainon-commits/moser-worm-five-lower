import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0471
def c34264 : Cut := ⟨34264,[(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-4305441243766195,-1668893509595131),(-5439393586742557,0),(0,4305441243766194)]⟩
def f34264 : AnnotatedLeaf := [⟨⟨59545400422874677,[0, 8, 2, 12, 1, 3, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12512193615053258,[0, 8, 2, 1, 9, 7, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t34264 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c34331 : Cut := ⟨34331,[(0,2358079250676146),(120262041784483484,127336279536511924),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839)]⟩
def f34331 : AnnotatedLeaf := [⟨⟨35152652335936504,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨36904941701991431,[0, 2, 1, 11, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t34331 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done))
def c34551 : Cut := ⟨34551,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2566741939946819),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f34551 : AnnotatedLeaf := [⟨⟨7041971988141425,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨65015622049786510,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t34551 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)
def c34553 : Cut := ⟨34553,[(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(-679924198342820,0),(-3498171010560034,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f34553 : AnnotatedLeaf := [⟨⟨20903770256283093,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨51153823781644842,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34553 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c34588 : Cut := ⟨34588,[(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6458161865649292,-4518005381570558),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34588 : AnnotatedLeaf := [⟨⟨46165696858345114,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨25891897179582821,[0, 9, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t34588 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (2,3) .done .done)))
def c34595 : Cut := ⟨34595,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-4305441243766195,-3767261088295421),(-2804687318164132,-2719696793371279),(-538180155470775,0)]⟩
def f34595 : AnnotatedLeaf := [⟨⟨47786429882331462,[2, 7, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24271164155596473,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34595 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c34600 : Cut := ⟨34600,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34600 : AnnotatedLeaf := [⟨⟨8305163949480453,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨63752430088447482,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t34600 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c34783 : Cut := ⟨34783,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(11558711371827932,12238635570170752),(-8610882487532389,-8341792409797002),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f34783 : AnnotatedLeaf := [⟨⟨14840161043825169,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨57217432994102766,[2, 7, 10, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t34783 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done))
def cuts : List Cut := [c34264,c34331,c34551,c34553,c34588,c34595,c34600,c34783]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34264,t34264,c34264.box),(f34331,t34331,c34331.box),(f34551,t34551,c34551.box),(f34553,t34553,c34553.box),(f34588,t34588,c34588.box),(f34595,t34595,c34595.box),(f34600,t34600,c34600.box),(f34783,t34783,c34783.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34264 : FifthStrict.CornerKernel.rawCheck f34264 t34264 c34264.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34264 : StrictCut c34264 := physical c34264 f34264 t34264 check34264
theorem check34331 : FifthStrict.CornerKernel.rawCheck f34331 t34331 c34331.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34331 : StrictCut c34331 := physical c34331 f34331 t34331 check34331
theorem check34551 : FifthStrict.CornerKernel.rawCheck f34551 t34551 c34551.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34551 : StrictCut c34551 := physical c34551 f34551 t34551 check34551
theorem check34553 : FifthStrict.CornerKernel.rawCheck f34553 t34553 c34553.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34553 : StrictCut c34553 := physical c34553 f34553 t34553 check34553
theorem check34588 : FifthStrict.CornerKernel.rawCheck f34588 t34588 c34588.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34588 : StrictCut c34588 := physical c34588 f34588 t34588 check34588
theorem check34595 : FifthStrict.CornerKernel.rawCheck f34595 t34595 c34595.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34595 : StrictCut c34595 := physical c34595 f34595 t34595 check34595
theorem check34600 : FifthStrict.CornerKernel.rawCheck f34600 t34600 c34600.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34600 : StrictCut c34600 := physical c34600 f34600 t34600 check34600
theorem check34783 : FifthStrict.CornerKernel.rawCheck f34783 t34783 c34783.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34783 : StrictCut c34783 := physical c34783 f34783 t34783 check34783
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34264
  · exact area34331
  · exact area34551
  · exact area34553
  · exact area34588
  · exact area34595
  · exact area34600
  · exact area34783
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0471
