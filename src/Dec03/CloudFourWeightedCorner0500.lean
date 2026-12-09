import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0500
def c29113 : Cut := ⟨29113,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29113 : AnnotatedLeaf := [⟨⟨565881256346774,[9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨31877118682481773,[7, 0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨39614594099099387,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t29113 : CornerProof.Search := (.branch (0,3) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)
def c29132 : Cut := ⟨29132,[(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(0,14148475504056880),(-14958332363542032,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4202585513460516),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29132 : AnnotatedLeaf := [⟨⟨38521137436932856,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19386131309737370,[2, 5, 10, 1, 4, 7, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14150325291257709,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t29132 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c29141 : Cut := ⟨29141,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f29141 : AnnotatedLeaf := [⟨⟨18939339821497738,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23894804123239447,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29223450093190749,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t29141 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c29143 : Cut := ⟨29143,[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-13598483966856393),(-16537575957946830,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f29143 : AnnotatedLeaf := [⟨⟨24934830474291308,[4, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40721943251424454,[2, 1, 11, 6, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6400820312212173,[4, 7, 8, 10, 1]⟩,.terminal⟩]
def t29143 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c29184 : Cut := ⟨29184,[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29184 : AnnotatedLeaf := [⟨⟨12749741345689670,[2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21768549727348519,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37539302964889745,[2, 3, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t29184 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c29252 : Cut := ⟨29252,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f29252 : AnnotatedLeaf := [⟨⟨26104880548469298,[4, 0, 2, 5, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨15573637094977088,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30379076394481548,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t29252 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (1,1) .done .done) .done) .done)
def c29275 : Cut := ⟨29275,[(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-4079545190056918,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f29275 : AnnotatedLeaf := [⟨⟨34163705308495148,[0, 9, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14593963447542850,[0, 9, 2, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23299925281889937,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29275 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c29282 : Cut := ⟨29282,[(0,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]⟩
def f29282 : AnnotatedLeaf := [⟨⟨23024539964509021,[0, 9, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14273113247088514,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨34759940826330400,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t29282 : CornerProof.Search := (.branch (0,3) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c29113,c29132,c29141,c29143,c29184,c29252,c29275,c29282]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29113,t29113,c29113.box),(f29132,t29132,c29132.box),(f29141,t29141,c29141.box),(f29143,t29143,c29143.box),(f29184,t29184,c29184.box),(f29252,t29252,c29252.box),(f29275,t29275,c29275.box),(f29282,t29282,c29282.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29113 : FifthStrict.CornerKernel.rawCheck f29113 t29113 c29113.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29113 : StrictCut c29113 := physical c29113 f29113 t29113 check29113
theorem check29132 : FifthStrict.CornerKernel.rawCheck f29132 t29132 c29132.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29132 : StrictCut c29132 := physical c29132 f29132 t29132 check29132
theorem check29141 : FifthStrict.CornerKernel.rawCheck f29141 t29141 c29141.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29141 : StrictCut c29141 := physical c29141 f29141 t29141 check29141
theorem check29143 : FifthStrict.CornerKernel.rawCheck f29143 t29143 c29143.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29143 : StrictCut c29143 := physical c29143 f29143 t29143 check29143
theorem check29184 : FifthStrict.CornerKernel.rawCheck f29184 t29184 c29184.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29184 : StrictCut c29184 := physical c29184 f29184 t29184 check29184
theorem check29252 : FifthStrict.CornerKernel.rawCheck f29252 t29252 c29252.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29252 : StrictCut c29252 := physical c29252 f29252 t29252 check29252
theorem check29275 : FifthStrict.CornerKernel.rawCheck f29275 t29275 c29275.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29275 : StrictCut c29275 := physical c29275 f29275 t29275 check29275
theorem check29282 : FifthStrict.CornerKernel.rawCheck f29282 t29282 c29282.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29282 : StrictCut c29282 := physical c29282 f29282 t29282 check29282
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29113
  · exact area29132
  · exact area29141
  · exact area29143
  · exact area29184
  · exact area29252
  · exact area29275
  · exact area29282
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0500
