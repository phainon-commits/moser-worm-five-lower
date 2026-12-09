import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0589
def c27421 : Cut := ⟨27421,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27421 : AnnotatedLeaf := [⟨⟨3067773664434694,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1876886599987219,[0, 9, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨33510398413289201,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23848045542437416,[2, 7, 10, 1, 8, 4, 5, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9754489817779402,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27421 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)
def c27444 : Cut := ⟨27444,[(4716158501352293,9432317002704587),(424454265121706416,452751216129820178),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17017003954118780),(-5439393586742557,0),(6458161865649291,8610882487532388)]⟩
def f27444 : AnnotatedLeaf := [⟨⟨8164658062397021,[2, 6, 12, 1, 9, 4, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4317337020110470,[8, 0, 2, 12, 1, 9, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18728202063556216,[2, 1, 9, 4, 10, 11, 0]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1790778931701065,[8, 11, 0, 2, 12, 1, 9]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨39056617960163161,[2, 12, 1, 9, 4, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t27444 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (0,1) .done .done) .done) .done)
def c27781 : Cut := ⟨27781,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f27781 : AnnotatedLeaf := [⟨⟨13510073118024337,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨11647299212125342,[9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6178430250368788,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20385425610895921,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨20336365846513545,[4, 12, 0, 8, 1, 11]⟩,(.rotate 3 .terminal)⟩]
def t27781 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)
def c27811 : Cut := ⟨27811,[(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(3537118876014220,10611356628042660),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,2152720621883097)]⟩
def f27811 : AnnotatedLeaf := [⟨⟨3363159218626958,[4, 0, 2, 3, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨1381608889365167,[2, 3, 1, 11, 6, 4, 7, 12, 9]⟩,.terminal⟩,⟨⟨15130892755238719,[2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28310802444952102,[8, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23871130729744987,[8, 3, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t27811 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,1) .done .done) .done) .done)
def c27878 : Cut := ⟨27878,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f27878 : AnnotatedLeaf := [⟨⟨47793078588740263,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨10065154749063406,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨2446117741253992,[2, 10, 3, 6, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨5887569982319904,[0, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5865672976550368,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩]
def t27878 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c27880 : Cut := ⟨27880,[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-1883630544147711,-1614540466412324)]⟩
def f27880 : AnnotatedLeaf := [⟨⟨8631642568605091,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9781648478841975,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27378362766582507,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5493662106367559,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨20772278117530802,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def t27880 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def c27913 : Cut := ⟨27913,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def f27913 : AnnotatedLeaf := [⟨⟨1012692598750238,[0, 9, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21556937614476584,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12714330154309206,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11339623085416178,[0, 9, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25434010584975728,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t27913 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)
def c27954 : Cut := ⟨27954,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27954 : AnnotatedLeaf := [⟨⟨23365863336062464,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3670738287427690,[9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3866469267057367,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17337868871660167,[9, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23816654275720245,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t27954 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done (.branch (0,3) .done .done)))
def cuts : List Cut := [c27421,c27444,c27781,c27811,c27878,c27880,c27913,c27954]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27421,t27421,c27421.box),(f27444,t27444,c27444.box),(f27781,t27781,c27781.box),(f27811,t27811,c27811.box),(f27878,t27878,c27878.box),(f27880,t27880,c27880.box),(f27913,t27913,c27913.box),(f27954,t27954,c27954.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27421 : FifthStrict.CornerKernel.rawCheck f27421 t27421 c27421.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27421 : StrictCut c27421 := physical c27421 f27421 t27421 check27421
theorem check27444 : FifthStrict.CornerKernel.rawCheck f27444 t27444 c27444.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27444 : StrictCut c27444 := physical c27444 f27444 t27444 check27444
theorem check27781 : FifthStrict.CornerKernel.rawCheck f27781 t27781 c27781.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27781 : StrictCut c27781 := physical c27781 f27781 t27781 check27781
theorem check27811 : FifthStrict.CornerKernel.rawCheck f27811 t27811 c27811.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27811 : StrictCut c27811 := physical c27811 f27811 t27811 check27811
theorem check27878 : FifthStrict.CornerKernel.rawCheck f27878 t27878 c27878.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27878 : StrictCut c27878 := physical c27878 f27878 t27878 check27878
theorem check27880 : FifthStrict.CornerKernel.rawCheck f27880 t27880 c27880.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27880 : StrictCut c27880 := physical c27880 f27880 t27880 check27880
theorem check27913 : FifthStrict.CornerKernel.rawCheck f27913 t27913 c27913.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27913 : StrictCut c27913 := physical c27913 f27913 t27913 check27913
theorem check27954 : FifthStrict.CornerKernel.rawCheck f27954 t27954 c27954.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27954 : StrictCut c27954 := physical c27954 f27954 t27954 check27954
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27421
  · exact area27444
  · exact area27781
  · exact area27811
  · exact area27878
  · exact area27880
  · exact area27913
  · exact area27954
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0589
