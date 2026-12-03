import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0605
def c5024 : Cut := ⟨5024,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5024 : AnnotatedLeaf := [⟨⟨1634596184503305,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16371552523094870,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5073569287487794,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2633645326340808,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨46344230716501156,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5024 : CornerProof.Search := .done
theorem check5024 : FifthStrict.CornerKernel.rawCheck f5024 t5024 c5024.box = true := by decide +kernel
theorem area5024 : StrictCut c5024 := physical c5024 f5024 t5024 check5024
def c5031 : Cut := ⟨5031,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5031 : AnnotatedLeaf := [⟨⟨2978161114174644,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7654677854361114,[6, 2, 7, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11228751019831374,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1450311193594313,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨48745692855966488,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5031 : CornerProof.Search := .done
theorem check5031 : FifthStrict.CornerKernel.rawCheck f5031 t5031 c5031.box = true := by decide +kernel
theorem area5031 : StrictCut c5031 := physical c5031 f5031 t5031 check5031
def c5044 : Cut := ⟨5044,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f5044 : AnnotatedLeaf := [⟨⟨10641302709416265,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8203036072932152,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3342977399746409,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6804848892906678,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43065428962926430,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5044 : CornerProof.Search := .done
theorem check5044 : FifthStrict.CornerKernel.rawCheck f5044 t5044 c5044.box = true := by decide +kernel
theorem area5044 : StrictCut c5044 := physical c5044 f5044 t5044 check5044
def c5048 : Cut := ⟨5048,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f5048 : AnnotatedLeaf := [⟨⟨10641302709416265,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8203036072932152,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3342977399746409,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6804848892906678,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43065428962926430,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5048 : CornerProof.Search := .done
theorem check5048 : FifthStrict.CornerKernel.rawCheck f5048 t5048 c5048.box = true := by decide +kernel
theorem area5048 : StrictCut c5048 := physical c5048 f5048 t5048 check5048
def c5050 : Cut := ⟨5050,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f5050 : AnnotatedLeaf := [⟨⟨10641302709416265,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8203036072932152,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3342977399746409,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6804848892906678,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43065428962926430,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5050 : CornerProof.Search := .done
theorem check5050 : FifthStrict.CornerKernel.rawCheck f5050 t5050 c5050.box = true := by decide +kernel
theorem area5050 : StrictCut c5050 := physical c5050 f5050 t5050 check5050
def c5052 : Cut := ⟨5052,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4095295358817743)]⟩
def f5052 : AnnotatedLeaf := [⟨⟨10641302709416265,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8203036072932152,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3342977399746409,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6804848892906678,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43065428962926430,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5052 : CornerProof.Search := .done
theorem check5052 : FifthStrict.CornerKernel.rawCheck f5052 t5052 c5052.box = true := by decide +kernel
theorem area5052 : StrictCut c5052 := physical c5052 f5052 t5052 check5052
def c5053 : Cut := ⟨5053,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(20357711467595,2152720621883097)]⟩
def f5053 : AnnotatedLeaf := [⟨⟨13052290574583035,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨3492661631035080,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19985743537872964,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2308659884679824,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨33218238409757030,[0, 9, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t5053 : CornerProof.Search := .done
theorem check5053 : FifthStrict.CornerKernel.rawCheck f5053 t5053 c5053.box = true := by decide +kernel
theorem area5053 : StrictCut c5053 := physical c5053 f5053 t5053 check5053
def c5054 : Cut := ⟨5054,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f5054 : AnnotatedLeaf := [⟨⟨10641302709416265,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8203036072932152,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3342977399746409,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6804848892906678,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43065428962926430,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5054 : CornerProof.Search := .done
theorem check5054 : FifthStrict.CornerKernel.rawCheck f5054 t5054 c5054.box = true := by decide +kernel
theorem area5054 : StrictCut c5054 := physical c5054 f5054 t5054 check5054
def c5058 : Cut := ⟨5058,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f5058 : AnnotatedLeaf := [⟨⟨10641302709416265,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8203036072932152,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3342977399746409,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6804848892906678,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43065428962926430,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5058 : CornerProof.Search := .done
theorem check5058 : FifthStrict.CornerKernel.rawCheck f5058 t5058 c5058.box = true := by decide +kernel
theorem area5058 : StrictCut c5058 := physical c5058 f5058 t5058 check5058
def c5062 : Cut := ⟨5062,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f5062 : AnnotatedLeaf := [⟨⟨10641302709416265,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8203036072932152,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3342977399746409,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6804848892906678,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43065428962926430,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5062 : CornerProof.Search := .done
theorem check5062 : FifthStrict.CornerKernel.rawCheck f5062 t5062 c5062.box = true := by decide +kernel
theorem area5062 : StrictCut c5062 := physical c5062 f5062 t5062 check5062
def c5065 : Cut := ⟨5065,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f5065 : AnnotatedLeaf := [⟨⟨10641302709416265,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8203036072932152,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3342977399746409,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6804848892906678,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43065428962926430,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5065 : CornerProof.Search := .done
theorem check5065 : FifthStrict.CornerKernel.rawCheck f5065 t5065 c5065.box = true := by decide +kernel
theorem area5065 : StrictCut c5065 := physical c5065 f5065 t5065 check5065
def c5069 : Cut := ⟨5069,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,3690395091007342)]⟩
def f5069 : AnnotatedLeaf := [⟨⟨10641302709416265,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8203036072932152,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3342977399746409,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6804848892906678,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43065428962926430,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5069 : CornerProof.Search := .done
theorem check5069 : FifthStrict.CornerKernel.rawCheck f5069 t5069 c5069.box = true := by decide +kernel
theorem area5069 : StrictCut c5069 := physical c5069 f5069 t5069 check5069
def c5071 : Cut := ⟨5071,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f5071 : AnnotatedLeaf := [⟨⟨10641302709416265,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8203036072932152,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3342977399746409,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6804848892906678,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43065428962926430,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5071 : CornerProof.Search := .done
theorem check5071 : FifthStrict.CornerKernel.rawCheck f5071 t5071 c5071.box = true := by decide +kernel
theorem area5071 : StrictCut c5071 := physical c5071 f5071 t5071 check5071
def c5107 : Cut := ⟨5107,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f5107 : AnnotatedLeaf := [⟨⟨2499765847440446,[4, 7, 12, 0, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8256648940509003,[4, 7, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31056776697313974,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5410695208765071,[4, 7, 12, 0, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24833707343899441,[4, 7, 12, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5107 : CornerProof.Search := .done
theorem check5107 : FifthStrict.CornerKernel.rawCheck f5107 t5107 c5107.box = true := by decide +kernel
theorem area5107 : StrictCut c5107 := physical c5107 f5107 t5107 check5107
def c5110 : Cut := ⟨5110,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f5110 : AnnotatedLeaf := [⟨⟨2499765847440446,[4, 7, 12, 0, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8256648940509003,[4, 7, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31056776697313974,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5410695208765071,[4, 7, 12, 0, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24833707343899441,[4, 7, 12, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5110 : CornerProof.Search := .done
theorem check5110 : FifthStrict.CornerKernel.rawCheck f5110 t5110 c5110.box = true := by decide +kernel
theorem area5110 : StrictCut c5110 := physical c5110 f5110 t5110 check5110
def c5125 : Cut := ⟨5125,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f5125 : AnnotatedLeaf := [⟨⟨2499765847440446,[4, 7, 12, 0, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8256648940509003,[4, 7, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31056776697313974,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5410695208765071,[4, 7, 12, 0, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24833707343899441,[4, 7, 12, 9, 2, 5, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t5125 : CornerProof.Search := .done
theorem check5125 : FifthStrict.CornerKernel.rawCheck f5125 t5125 c5125.box = true := by decide +kernel
theorem area5125 : StrictCut c5125 := physical c5125 f5125 t5125 check5125
def c5127 : Cut := ⟨5127,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5127 : AnnotatedLeaf := [⟨⟨2499765847440446,[4, 7, 12, 0, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8256648940509003,[4, 7, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31056776697313974,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5410695208765071,[4, 7, 12, 0, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24833707343899441,[4, 7, 12, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5127 : CornerProof.Search := .done
theorem check5127 : FifthStrict.CornerKernel.rawCheck f5127 t5127 c5127.box = true := by decide +kernel
theorem area5127 : StrictCut c5127 := physical c5127 f5127 t5127 check5127
def c5147 : Cut := ⟨5147,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f5147 : AnnotatedLeaf := [⟨⟨28159447442389921,[0, 9, 6, 2, 7, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24196019998713950,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9667949603511013,[0, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1737059490888912,[0, 9, 6, 2, 7, 10, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨8297117502424137,[0, 9, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t5147 : CornerProof.Search := .done
theorem check5147 : FifthStrict.CornerKernel.rawCheck f5147 t5147 c5147.box = true := by decide +kernel
theorem area5147 : StrictCut c5147 := physical c5147 f5147 t5147 check5147
def cuts : List Cut := [c5024,c5031,c5044,c5048,c5050,c5052,c5053,c5054,c5058,c5062,c5065,c5069,c5071,c5107,c5110,c5125,c5127,c5147]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5024
  · exact area5031
  · exact area5044
  · exact area5048
  · exact area5050
  · exact area5052
  · exact area5053
  · exact area5054
  · exact area5058
  · exact area5062
  · exact area5065
  · exact area5069
  · exact area5071
  · exact area5107
  · exact area5110
  · exact area5125
  · exact area5127
  · exact area5147
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0605
