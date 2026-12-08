import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨25759365917870592,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨15593064382479104,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨30705163737578240,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-874052130496602)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done
def boxR02 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨17153954786354176,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨41278184715260160,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨13625454536313600,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨4367650840204800,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨54579473299892480,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨13110469897830656,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨9173507279799040,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨52810457742378496,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨1813816899281920,[6, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨8259812116468480,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def boxR05L : Box := [(70742377520284405,73100456770960552),(344869090411386463,345311230270888240),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩] .done
def boxR05R : Box := [(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def boxR05RL : Box := [(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-8341792409797002),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩] .done
def boxR05RR : Box := [(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8341792409797002,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def boxR05RRL : Box := [(70742377520284405,73100456770960552),(345311230270888240,345532300200639129),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8341792409797002,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩] .done
def boxR05RRR : Box := [(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8341792409797002,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def boxR05RRRL : Box := [(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(10611356628042660,12379916066049770),(-14958332363542032,-14278408165199213),(-8341792409797002,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR05RRRR : Box := [(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(12379916066049770,14148475504056880),(-14958332363542032,-14278408165199213),(-8341792409797002,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR05RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done
def boxR06 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-863462546476788)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done
def boxR07 : Box := [(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9956332876209325,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def boxR07L : Box := [(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9956332876209325,-9821787837341632),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨51485031821269760,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨20572562216658176,[9, 6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)
def boxR07R : Box := [(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9821787837341632,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR08 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def boxR08L : Box := [(70742377520284405,73100456770960552),(344869090411386463,345311230270888240),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨60503225146166272,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨11554368891761664,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR08R : Box := [(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def boxR08RL : Box := [(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9956332876209325),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR08RL : FullHigh.Rule := .corner [⟨⟨60503225146166272,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨11554368891761664,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR08RR : Box := [(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩] .done
def boxR09 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def boxR09L : Box := [(70742377520284405,73100456770960552),(344869090411386463,345311230270888240),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨60503225146166272,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨11554368891761664,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR09R : Box := [(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def boxR09RL : Box := [(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9956332876209325),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR09RL : FullHigh.Rule := .corner [⟨⟨60503225146166272,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨11554368891761664,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR09RR : Box := [(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9956332876209325,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def boxR09RRL : Box := [(70742377520284405,73100456770960552),(345311230270888240,345532300200639129),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9956332876209325,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨60503225146166272,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨11554368891761664,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) .done .done))
def boxR09RRR : Box := [(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9956332876209325,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def boxR09RRRL : Box := [(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(10611356628042660,12379916066049770),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9956332876209325,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR09RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR09RRRR : Box := [(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(12379916066049770,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9956332876209325,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR09RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done
def boxR10 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2415480800270222)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨8220741881902336,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨45913352017660160,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨17923500138365440,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR11 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-851678968123766)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done
def boxR12 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2372741279518506)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨8013999995495680,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨46301715188863232,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨17741878853569024,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR13 : Box := [(71921417145622478,73100456770960552),(345974440060140906,346195509989891795),(6189958033024885,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1190511789688612)]
def boxR13L : Box := [(71921417145622478,73100456770960552),(345974440060140906,346195509989891795),(6189958033024885,7074237752028440),(-13598483966856393,-13258521867684984),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1190511789688612)]
def ruleR13L : FullHigh.Rule := .corner [⟨⟨26960264362120960,[6, 2, 7, 10, 1, 11, 8, 12, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23761770957157376,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13409079695562496,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4168171390647552,[7, 1, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3758307632439552,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR13R : Box := [(71921417145622478,73100456770960552),(345974440060140906,346195509989891795),(6189958033024885,7074237752028440),(-13258521867684984,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1190511789688612)]
def boxR13RL : Box := [(71921417145622478,73100456770960552),(345974440060140906,346195509989891795),(6189958033024885,6632097892526662),(-13258521867684984,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1190511789688612)]
def ruleR13RL : FullHigh.Rule := .corner [⟨⟨26960264362120960,[6, 2, 7, 10, 1, 11, 8, 12, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23761770957157376,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13409079695562496,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4168171390647552,[7, 1, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3758307632439552,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR13RR : Box := [(71921417145622478,73100456770960552),(345974440060140906,346195509989891795),(6632097892526662,7074237752028440),(-13258521867684984,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1190511789688612)]
def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done
def boxR14 : Box := [(71921417145622478,73100456770960552),(345753370130390018,345974440060140906),(6189958033024885,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1215541715553627)]
def boxR14L : Box := [(71921417145622478,73100456770960552),(345753370130390018,345974440060140906),(6189958033024885,7074237752028440),(-13598483966856393,-13258521867684984),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1215541715553627)]
def ruleR14L : FullHigh.Rule := .corner [⟨⟨19857806930292736,[2, 7, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨52199787107635200,[7, 1, 8, 5, 4, 0, 9, 6, 2]⟩,.terminal⟩] .done
def boxR14R : Box := [(71921417145622478,73100456770960552),(345753370130390018,345974440060140906),(6189958033024885,7074237752028440),(-13258521867684984,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1215541715553627)]
def boxR14RL : Box := [(71921417145622478,73100456770960552),(345753370130390018,345974440060140906),(6189958033024885,6632097892526662),(-13258521867684984,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1215541715553627)]
def ruleR14RL : FullHigh.Rule := .corner [⟨⟨6933552896278784,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨41546981638556928,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 0, 9]⟩,.terminal⟩,⟨⟨14688188466609920,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨8888871036482304,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR14RR : Box := [(71921417145622478,73100456770960552),(345753370130390018,345974440060140906),(6632097892526662,7074237752028440),(-13258521867684984,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1215541715553627)]
def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done
def boxR15 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨60781697262383104,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨8641903742673408,[7, 1, 3, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨2633993032871424,[6, 2, 7, 10, 1, 3, 5, 4, 0]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05L,boxR05L),(ruleR05RL,boxR05RL),(ruleR05RRL,boxR05RRL),(ruleR05RRRL,boxR05RRRL),(ruleR05RRRR,boxR05RRRR),(ruleR06,boxR06),(ruleR07L,boxR07L),(ruleR07R,boxR07R),(ruleR08L,boxR08L),(ruleR08RL,boxR08RL),(ruleR08RR,boxR08RR),(ruleR09L,boxR09L),(ruleR09RL,boxR09RL),(ruleR09RRL,boxR09RRL),(ruleR09RRRL,boxR09RRRL),(ruleR09RRRR,boxR09RRRR),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13L,boxR13L),(ruleR13RL,boxR13RL),(ruleR13RR,boxR13RR),(ruleR14L,boxR14L),(ruleR14RL,boxR14RL),(ruleR14RR,boxR14RR),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,29398,6,0),boxR00),((768,29414,1,0),boxR01),((768,29430,9,0),boxR02),((768,29439,9,0),boxR03),((768,29439,14,0),boxR04),((768,29439,15,0),boxR05),((768,29444,1,0),boxR06),((768,29459,0,0),boxR07),((768,29459,8,0),boxR08),((768,29459,14,0),boxR09),((768,29496,6,0),boxR10),((768,29519,1,0),boxR11),((768,29519,9,0),boxR12),((768,29540,0,0),boxR13),((768,29540,1,0),boxR14),((768,29545,7,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,29398,6,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,29414,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,29430,9,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,29439,9,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,29439,14,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit
theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit
theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit
theorem geometryR05RRRR : EfficientHigh.check ruleR05RRRR boxR05RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRR boxR05RRRR).symm.trans geometryR05RRRR) hit
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 2 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (768,29439,15,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,29444,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : stationaryView.lookup (768,29459,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit
theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit
theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (768,29459,8,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit
theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit
theorem geometryR09RRRL : EfficientHigh.check ruleR09RRRL boxR09RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRL boxR09RRRL).symm.trans geometryR09RRRL) hit
theorem geometryR09RRRR : EfficientHigh.check ruleR09RRRR boxR09RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRR boxR09RRRR).symm.trans geometryR09RRRR) hit
theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 2 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right
theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (768,29459,14,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,29496,6,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,29519,1,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,29519,9,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit
theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit
theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit
theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right
theorem source_R13 : stationaryView.lookup (768,29540,0,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit
theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit
theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit
theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right
theorem source_R14 : stationaryView.lookup (768,29540,1,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,29545,7,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B040
