import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0290
def c28896 : Cut := ⟨28896,[(67205258644270184,68384298269608258),(343984810692382908,344869090411386463),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28896 : AnnotatedLeaf := [⟨⟨27988363978998347,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15238394342100794,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28830835716828794,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28896 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done .done))
def c29036 : Cut := ⟨29036,[(68384298269608258,70742377520284405),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29036 : AnnotatedLeaf := [⟨⟨18606933509575418,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33530397167333698,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19920263361018819,[5, 10, 1, 7, 0, 9, 8]⟩,(.rotate 3 .terminal)⟩]
def t29036 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c29055 : Cut := ⟨29055,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29055 : AnnotatedLeaf := [⟨⟨33185412140447487,[0, 5, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨8859642595973884,[0, 2, 1, 3, 7, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨30012539301506563,[0, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29055 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c29194 : Cut := ⟨29194,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,6458161865649291)]⟩
def f29194 : AnnotatedLeaf := [⟨⟨30264473979310994,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34355964048645188,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨7437156009971752,[9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t29194 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c29218 : Cut := ⟨29218,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4528557495641472,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f29218 : AnnotatedLeaf := [⟨⟨39702511857815439,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24377642509384814,[9, 8, 5, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7977439670727682,[9, 8, 1, 11, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t29218 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done .done))
def c29298 : Cut := ⟨29298,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]⟩
def f29298 : AnnotatedLeaf := [⟨⟨26783315956092783,[4, 0, 9, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨13339874796949134,[9, 2, 10, 1, 4, 7, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31934403284886018,[9, 8, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t29298 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def c29322 : Cut := ⟨29322,[(0,4716158501352293),(120262041784483484,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,11891606377428077),(10878787173485113,16318180760227669),(8610882487532388,16143334449446519),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f29322 : AnnotatedLeaf := [⟨⟨13116108743030696,[12, 0, 8, 1, 6, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28569517237952344,[0, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30371968056944894,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29322 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c29347 : Cut := ⟨29347,[(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]⟩
def f29347 : AnnotatedLeaf := [⟨⟨5313730186771992,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16453700197910741,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨50290163653245201,[0, 9, 8, 1, 6, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t29347 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c28896,c29036,c29055,c29194,c29218,c29298,c29322,c29347]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28896,t28896,c28896.box),(f29036,t29036,c29036.box),(f29055,t29055,c29055.box),(f29194,t29194,c29194.box),(f29218,t29218,c29218.box),(f29298,t29298,c29298.box),(f29322,t29322,c29322.box),(f29347,t29347,c29347.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28896 : FifthStrict.CornerKernel.rawCheck f28896 t28896 c28896.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28896 : StrictCut c28896 := physical c28896 f28896 t28896 check28896
theorem check29036 : FifthStrict.CornerKernel.rawCheck f29036 t29036 c29036.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29036 : StrictCut c29036 := physical c29036 f29036 t29036 check29036
theorem check29055 : FifthStrict.CornerKernel.rawCheck f29055 t29055 c29055.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29055 : StrictCut c29055 := physical c29055 f29055 t29055 check29055
theorem check29194 : FifthStrict.CornerKernel.rawCheck f29194 t29194 c29194.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29194 : StrictCut c29194 := physical c29194 f29194 t29194 check29194
theorem check29218 : FifthStrict.CornerKernel.rawCheck f29218 t29218 c29218.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29218 : StrictCut c29218 := physical c29218 f29218 t29218 check29218
theorem check29298 : FifthStrict.CornerKernel.rawCheck f29298 t29298 c29298.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29298 : StrictCut c29298 := physical c29298 f29298 t29298 check29298
theorem check29322 : FifthStrict.CornerKernel.rawCheck f29322 t29322 c29322.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29322 : StrictCut c29322 := physical c29322 f29322 t29322 check29322
theorem check29347 : FifthStrict.CornerKernel.rawCheck f29347 t29347 c29347.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29347 : StrictCut c29347 := physical c29347 f29347 t29347 check29347
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28896
  · exact area29036
  · exact area29055
  · exact area29194
  · exact area29218
  · exact area29298
  · exact area29322
  · exact area29347
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0290
